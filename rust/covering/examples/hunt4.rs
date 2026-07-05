//! Campaña adversarial: búsqueda de f(A, x) >= 6 con |A| = 4 (Erdős #708).
//!
//! Genera familias candidatas del molde ES59 (ver hunt.rs), barre offsets
//! adversariales por anclas CRT + barrido denso local, y loguea a JSONL
//! cada instancia con f >= 5 (y TODA instancia con f >= 6, verificada con
//! el chequeo independiente covers()).
//!
//! Uso:
//!   hunt4 [--minutes M] [--threads T] [--out PATH] [--tmax N]
//!         [--cap N] [--umax P] [--qmax P] [--hits-per-task N]
//!
//! Defaults: 35 min, 12 threads, tmax 8, cap 30000 starts/A, umax 37,
//! qmax 17, 200 hits f=5 logueados por A (f>=6 nunca se trunca).
//!
//! Determinista módulo scheduling: el conjunto de instancias evaluadas al
//! agotar TAREAS es fijo; con presupuesto de tiempo, el corte es no
//! determinista pero cada línea logueada es un certificado verificable.

use covering::hunt::{
    adversarial_starts, assess, dyadic_prime_tuples, family_bad_triple_plus_one,
    family_semiprime_quartets, Candidate, Verdict,
};
use covering::instance::Instance;
use covering::solver::min_cover;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

struct Config {
    minutes: f64,
    threads: usize,
    out: String,
    t_max: u64,
    cap: usize,
    u_max: u64,
    q_max: u64,
    hits_per_task: usize,
}

fn parse_args() -> Config {
    let mut cfg = Config {
        minutes: 35.0,
        threads: 12,
        out: "/home/marche/erdos/708/hunt/results.jsonl".to_string(),
        t_max: 8,
        cap: 30_000,
        u_max: 37,
        q_max: 17,
        hits_per_task: 200,
    };
    let args: Vec<String> = std::env::args().collect();
    let mut i = 1;
    while i + 1 < args.len() + 1 {
        if i + 1 >= args.len() {
            break;
        }
        let (k, v) = (&args[i], &args[i + 1]);
        match k.as_str() {
            "--minutes" => cfg.minutes = v.parse().expect("minutes"),
            "--threads" => cfg.threads = v.parse().expect("threads"),
            "--out" => cfg.out = v.clone(),
            "--tmax" => cfg.t_max = v.parse().expect("tmax"),
            "--cap" => cfg.cap = v.parse().expect("cap"),
            "--umax" => cfg.u_max = v.parse().expect("umax"),
            "--qmax" => cfg.q_max = v.parse().expect("qmax"),
            "--hits-per-task" => cfg.hits_per_task = v.parse().expect("hits-per-task"),
            other => panic!("flag desconocida: {other}"),
        }
        i += 2;
    }
    assert!(cfg.threads >= 1 && cfg.threads <= 12, "máximo 12 threads");
    cfg
}

fn json_u64s(v: &[u64]) -> String {
    let items: Vec<String> = v.iter().map(|x| x.to_string()).collect();
    format!("[{}]", items.join(","))
}

fn json_u128s_as_strings(v: &[u128]) -> String {
    let items: Vec<String> = v.iter().map(|x| format!("\"{x}\"")).collect();
    format!("[{}]", items.join(","))
}

struct Shared {
    writer: Mutex<BufWriter<File>>,
    hist: Mutex<BTreeMap<usize, u64>>,
    max_f: Mutex<(usize, String)>, // (f máximo, línea JSON del testigo)
    tasks_done: AtomicUsize,
    instances: AtomicUsize,
    next: AtomicUsize,
}

impl Shared {
    fn log_line(&self, line: &str) {
        let mut w = self.writer.lock().unwrap();
        writeln!(w, "{line}").unwrap();
        w.flush().unwrap();
    }
}

fn main() {
    let cfg = parse_args();
    let out_dir = std::path::Path::new(&cfg.out)
        .parent()
        .expect("out tiene directorio")
        .to_path_buf();
    fs::create_dir_all(&out_dir).unwrap();

    // ---- generación de tareas ----
    let mut tasks: Vec<Candidate> = Vec::new();
    for t in dyadic_prime_tuples(3, 7, cfg.u_max) {
        tasks.extend(family_semiprime_quartets(&t));
        tasks.extend(family_bad_triple_plus_one(t[0], t[1], t[2]));
    }
    for q in dyadic_prime_tuples(4, 11, cfg.q_max) {
        tasks.extend(family_semiprime_quartets(&q));
    }
    // dedup por A (conservando la primera etiqueta) y orden por costo (max(A))
    let mut seen: BTreeSet<Vec<u64>> = BTreeSet::new();
    tasks.retain(|c| seen.insert(c.a.clone()));
    tasks.sort_by_key(|c| (*c.a.iter().max().unwrap(), c.a.clone()));

    let file = File::create(&cfg.out).unwrap();
    let shared = Shared {
        writer: Mutex::new(BufWriter::new(file)),
        hist: Mutex::new(BTreeMap::new()),
        max_f: Mutex::new((0, String::new())),
        tasks_done: AtomicUsize::new(0),
        instances: AtomicUsize::new(0),
        next: AtomicUsize::new(0),
    };
    shared.log_line(&format!(
        "{{\"type\":\"meta\",\"date\":\"2026-07-03\",\"n\":4,\"tasks\":{},\"minutes\":{},\"threads\":{},\"tmax\":{},\"cap\":{},\"umax\":{},\"qmax\":{}}}",
        tasks.len(), cfg.minutes, cfg.threads, cfg.t_max, cfg.cap, cfg.u_max, cfg.q_max
    ));

    let start_time = Instant::now();
    let budget = Duration::from_secs_f64(cfg.minutes * 60.0);
    let progress_path = out_dir.join("progress.txt");
    let f6_marker = out_dir.join("FOUND_F6.txt");

    std::thread::scope(|s| {
        for _ in 0..cfg.threads.min(tasks.len()) {
            s.spawn(|| {
                worker(
                    &tasks,
                    &shared,
                    &cfg,
                    start_time,
                    budget,
                    &progress_path,
                    &f6_marker,
                );
            });
        }
    });

    // ---- resumen final ----
    let hist = shared.hist.lock().unwrap().clone();
    let (mf, mf_line) = shared.max_f.lock().unwrap().clone();
    let hist_json: Vec<String> = hist.iter().map(|(f, c)| format!("\"{f}\":{c}")).collect();
    let done = shared.tasks_done.load(Ordering::SeqCst);
    let inst = shared.instances.load(Ordering::SeqCst);
    let summary = format!(
        "{{\"type\":\"summary\",\"elapsed_s\":{:.1},\"tasks_total\":{},\"tasks_done\":{},\"instances\":{},\"hist\":{{{}}},\"max_f\":{}}}",
        start_time.elapsed().as_secs_f64(),
        tasks.len(),
        done,
        inst,
        hist_json.join(","),
        mf
    );
    shared.log_line(&summary);
    println!("{summary}");
    if !mf_line.is_empty() {
        println!("MAX_F_WITNESS {mf_line}");
    }
    let marker = out_dir.join("DONE.marker");
    fs::write(&marker, format!("{summary}\n{mf_line}\n")).unwrap();
}

#[allow(clippy::too_many_arguments)]
fn worker(
    tasks: &[Candidate],
    shared: &Shared,
    cfg: &Config,
    start_time: Instant,
    budget: Duration,
    progress_path: &std::path::Path,
    f6_marker: &std::path::Path,
) {
    loop {
        let i = shared.next.fetch_add(1, Ordering::SeqCst);
        if i >= tasks.len() || start_time.elapsed() > budget {
            break;
        }
        let cand = &tasks[i];
        let starts = adversarial_starts(&cand.a, cfg.t_max, cfg.cap);
        let mut local_hist: BTreeMap<usize, u64> = BTreeMap::new();
        let mut task_max = 0usize;
        let mut hits = 0usize;
        let mut evaluated = 0usize;
        let mut truncated_by_time = false;

        for (j, &st) in starts.iter().enumerate() {
            if j.is_multiple_of(128) && start_time.elapsed() > budget {
                truncated_by_time = true;
                break;
            }
            evaluated += 1;
            match assess(&cand.a, st, 5) {
                Verdict::Exact { f, witness } => {
                    *local_hist.entry(f).or_insert(0) += 1;
                    task_max = task_max.max(f);
                    if f >= 5 {
                        // verificación independiente del testigo
                        let inst = Instance::new(cand.a.clone(), st);
                        assert!(inst.covers(&witness), "testigo inválido");
                        hits += 1;
                        if hits <= cfg.hits_per_task {
                            shared.log_line(&format!(
                                "{{\"type\":\"hit\",\"f\":{},\"a\":{},\"family\":\"{}\",\"primes\":{},\"start\":\"{}\",\"x\":\"{}\",\"witness\":{}}}",
                                f, json_u64s(&cand.a), cand.family, json_u64s(&cand.primes),
                                st, st - 1, json_u128s_as_strings(&witness)
                            ));
                        }
                        let mut mf = shared.max_f.lock().unwrap();
                        if f > mf.0 {
                            *mf = (
                                f,
                                format!(
                                    "{{\"f\":{},\"a\":{},\"start\":\"{}\",\"witness\":{}}}",
                                    f,
                                    json_u64s(&cand.a),
                                    st,
                                    json_u128s_as_strings(&witness)
                                ),
                            );
                        }
                    }
                }
                Verdict::ExceedsBound => {
                    // f >= 6: resolver exacto + doble verificación. GRANDE.
                    let inst = Instance::new(cand.a.clone(), st);
                    let cover = min_cover(&inst).expect("factible: A distinto => prod(A)|m!");
                    let f = cover.elements.len();
                    assert!(f >= 6, "inconsistencia bounded(5) vs exacto: f={f}");
                    assert!(inst.covers(&cover.elements), "testigo f>=6 inválido");
                    *local_hist.entry(f).or_insert(0) += 1;
                    task_max = task_max.max(f);
                    hits += 1;
                    let line = format!(
                        "{{\"type\":\"hit\",\"f\":{},\"a\":{},\"family\":\"{}\",\"primes\":{},\"start\":\"{}\",\"x\":\"{}\",\"witness\":{},\"BIG\":true}}",
                        f, json_u64s(&cand.a), cand.family, json_u64s(&cand.primes),
                        st, st - 1, json_u128s_as_strings(&cover.elements)
                    );
                    shared.log_line(&line);
                    let _ = fs::write(f6_marker, &line);
                    let mut mf = shared.max_f.lock().unwrap();
                    if f > mf.0 {
                        *mf = (f, line.clone());
                    }
                }
            }
        }

        shared.instances.fetch_add(evaluated, Ordering::SeqCst);
        {
            let mut h = shared.hist.lock().unwrap();
            for (f, c) in &local_hist {
                *h.entry(*f).or_insert(0) += c;
            }
        }
        if task_max >= 5 || truncated_by_time {
            shared.log_line(&format!(
                "{{\"type\":\"task\",\"a\":{},\"family\":\"{}\",\"n_starts\":{},\"evaluated\":{},\"max_f\":{},\"hits\":{},\"truncated_by_time\":{}}}",
                json_u64s(&cand.a), cand.family, starts.len(), evaluated, task_max, hits,
                truncated_by_time
            ));
        }
        let done = shared.tasks_done.fetch_add(1, Ordering::SeqCst) + 1;
        if done.is_multiple_of(5) || truncated_by_time {
            let mf = shared.max_f.lock().unwrap().0;
            let _ = fs::write(
                progress_path,
                format!(
                    "elapsed_s={:.0} tasks_done={}/{} instances={} max_f={}\n",
                    start_time.elapsed().as_secs_f64(),
                    done,
                    tasks.len(),
                    shared.instances.load(Ordering::SeqCst),
                    mf
                ),
            );
        }
    }
}
