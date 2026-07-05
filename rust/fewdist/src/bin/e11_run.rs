//! Corrida persistente/reanudable del pipeline por niveles (paso 2).
//!
//! ```text
//! e11_run --dir <ruta> [--s 5] [--to 7] [--no-filters] [--no-twins]
//!         [--no-inherit] [--no-cm] [--cm-strength cm4|cm5|cm6]
//!         [--max-nodes 20000] [--max-depth 30] [--certs] [--threads 12]
//! ```
//!
//! Corridas largas (presupuesto de máquina del proyecto):
//!
//! ```text
//! setsid nice -n 19 env RAYON_NUM_THREADS=12 \
//!   cargo run -p fewdist --release --features parallel --bin e11_run -- \
//!   --dir ~/erdos/132/fewdist-runs/s5 --s 5 --to 7 --certs \
//!   >> ~/erdos/132/fewdist-runs/s5/logs/run.log 2>&1 &
//! ```
//!
//! Estado observable: `<dir>/STATE`, markers `levels/level_NN.done`.
//! Re-lanzar el mismo comando reanuda desde el último nivel completo.

use std::process::ExitCode;

use fewdist::bnb::BnbParams;
use fewdist::cm::CmStrength;
use fewdist::run::{run_chain, PipelineConfig, RunDir};

fn arg_val(args: &[String], key: &str) -> Option<String> {
    args.iter()
        .position(|a| a == key)
        .and_then(|i| args.get(i + 1).cloned())
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(dir) = arg_val(&args, "--dir") else {
        eprintln!("falta --dir <ruta>");
        return ExitCode::FAILURE;
    };
    let s: usize = arg_val(&args, "--s").map_or(5, |v| v.parse().expect("--s"));
    let to: usize = arg_val(&args, "--to").map_or(7, |v| v.parse().expect("--to"));
    let max_nodes: u64 =
        arg_val(&args, "--max-nodes").map_or(20_000, |v| v.parse().expect("--max-nodes"));
    let max_depth: u32 =
        arg_val(&args, "--max-depth").map_or(30, |v| v.parse().expect("--max-depth"));
    let save_certs = args.iter().any(|a| a == "--certs");

    #[cfg(feature = "parallel")]
    {
        let threads: usize = arg_val(&args, "--threads").map_or_else(
            || {
                std::thread::available_parallelism()
                    .map(|x| x.get())
                    .unwrap_or(1)
                    .min(12)
            },
            |v| v.parse().expect("--threads"),
        );
        if std::env::var_os("RAYON_NUM_THREADS").is_none() {
            let _ = rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build_global();
        }
    }

    let cm_strength = match arg_val(&args, "--cm-strength").as_deref() {
        None | Some("cm4") => CmStrength::Cm4,
        Some("cm5") => CmStrength::Cm5,
        Some("cm6") => CmStrength::Cm6,
        Some(other) => {
            eprintln!("--cm-strength inválido: {other} (cm4|cm5|cm6)");
            return ExitCode::FAILURE;
        }
    };
    let cfg = PipelineConfig {
        s,
        geometric_filters: !args.iter().any(|a| a == "--no-filters"),
        twin_filter: !args.iter().any(|a| a == "--no-twins"),
        inheritance: !args.iter().any(|a| a == "--no-inherit"),
        cm: if args.iter().any(|a| a == "--no-cm") {
            None
        } else {
            Some(BnbParams {
                max_nodes,
                max_coord_depth: max_depth,
            })
        },
        cm_strength,
    };

    println!("e11_run: dir={dir} config={}", cfg.to_json());
    let rundir = match RunDir::open(&dir, &cfg) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("no se pudo abrir la corrida: {e}");
            return ExitCode::FAILURE;
        }
    };
    let _ = std::fs::create_dir_all(std::path::Path::new(&dir).join("logs"));
    if let Some(n) = rundir.latest_done(to) {
        println!("reanudando desde nivel {n}");
    }
    let t = std::time::Instant::now();
    let res = run_chain(&rundir, &cfg, to, save_certs, |r| {
        println!(
            "nivel {}: E1={} E2-killed={} CM-killed={} kept={} [E1 {:.1}s, E2 {:.1}s, CM {:.1}s] sha256={}",
            r.n,
            r.e1_kept,
            r.e2_killed,
            r.cm_killed,
            r.kept,
            r.e1_ms as f64 / 1000.0,
            r.e2_ms as f64 / 1000.0,
            r.cm_ms as f64 / 1000.0,
            &r.sha256_hex[..16],
        );
    });
    match res {
        Ok(_) => {
            println!("completo hasta nivel {to} en {:.1}s", t.elapsed().as_secs_f64());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("corrida abortada: {e}");
            ExitCode::FAILURE
        }
    }
}
