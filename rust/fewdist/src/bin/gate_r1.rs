//! GATE R1 (diseño §4-R1 / §2.8): costo REAL del filtro CM (E3) sobre
//! el nivel 6 completo de la cadena filtrada s=5 — los 349 769
//! supervivientes de los filtros §1.1.
//!
//! Kill-criteria del diseño: `L₆ post-E3 > 100k` o tiempo que explota
//! (presupuesto ≤ 7 h con margen 10×). Referencia estructural: la
//! cadena s=6 de S–Ö colapsa 537 230 → 20 229 (3.8%).
//!
//! ```text
//! RAYON_NUM_THREADS=12 nice -n 19 cargo run -p fewdist --release \
//!     --features parallel --bin gate_r1 -- [--sample N] [--max-nodes M]
//! ```

use std::time::Instant;

use fewdist::bnb::{cm_feasible, BnbParams, UnknownReason, Verdict};
use fewdist::cm::{cm_system_with, CmStrength};
use fewdist::filters::geometric_filters;
use fewdist::orderly::next_level;
use fewdist::Coloring;

#[cfg(feature = "parallel")]
use rayon::prelude::*;

fn arg_val(key: &str) -> Option<String> {
    let args: Vec<String> = std::env::args().collect();
    args.iter()
        .position(|a| a == key)
        .and_then(|i| args.get(i + 1).cloned())
}

fn main() {
    #[cfg(feature = "parallel")]
    if std::env::var_os("RAYON_NUM_THREADS").is_none() {
        let n = std::thread::available_parallelism()
            .map(|x| x.get())
            .unwrap_or(1)
            .min(12);
        let _ = rayon::ThreadPoolBuilder::new().num_threads(n).build_global();
    }

    let sample: usize = arg_val("--sample").map_or(0, |v| v.parse().expect("--sample"));
    let strength = match arg_val("--strength").as_deref() {
        None | Some("cm4") => CmStrength::Cm4,
        Some("cm5") => CmStrength::Cm5,
        Some("cm6") => CmStrength::Cm6,
        Some(o) => panic!("--strength inválido: {o}"),
    };
    let params = BnbParams {
        max_nodes: arg_val("--max-nodes").map_or(20_000, |v| v.parse().expect("--max-nodes")),
        max_coord_depth: arg_val("--max-depth").map_or(30, |v| v.parse().expect("--max-depth")),
    };

    // cadena filtrada s=5 hasta n=6 (validada: 3 / 23 / 916 / 349769)
    println!("generando cadena filtrada s=5 hasta n=6…");
    let filters = geometric_filters();
    let t = Instant::now();
    let mut level = vec![Coloring::single_edge()];
    for _ in 3..=6 {
        level = next_level(&level, 5, &filters);
    }
    println!("nivel 6 filtrado: {} candidatos en {:.1}s", level.len(), t.elapsed().as_secs_f64());
    assert_eq!(level.len(), 349_769, "la cadena filtrada cambió: revisar antes del gate");

    let input: Vec<Coloring> = if sample > 0 {
        // muestreo determinista equiespaciado
        let step = (level.len() / sample).max(1);
        level.iter().step_by(step).take(sample).cloned().collect()
    } else {
        level
    };
    println!(
        "GATE R1: E3 sobre {} candidatos (max_nodes={}, max_depth={}, strength={})",
        input.len(),
        params.max_nodes,
        params.max_coord_depth,
        strength.as_str()
    );

    let t = Instant::now();
    let work = |g: &Coloring| -> (bool, u64, u8) {
        let sys = cm_system_with(g, strength);
        match cm_feasible(&sys, &params) {
            Verdict::Infeasible(_) => (true, 0, 0),
            Verdict::Unknown(info) => (
                false,
                info.nodes_used,
                match info.reason {
                    UnknownReason::NodeBudget => 1,
                    UnknownReason::DepthCap => 2,
                    UnknownReason::FeasiblePoint => 3,
                },
            ),
        }
    };
    // por chunks: progreso observable en corridas largas
    let mut verdicts: Vec<(bool, u64, u8)> = Vec::with_capacity(input.len());
    for chunk in input.chunks(8192) {
        let part: Vec<(bool, u64, u8)> = {
            #[cfg(feature = "parallel")]
            {
                chunk.par_iter().map(work).collect()
            }
            #[cfg(not(feature = "parallel"))]
            {
                chunk.iter().map(work).collect()
            }
        };
        verdicts.extend(part);
        let killed_so_far = verdicts.iter().filter(|v| v.0).count();
        println!(
            "progreso: {}/{} (killed {} = {:.1}%) [{:.0}s]",
            verdicts.len(),
            input.len(),
            killed_so_far,
            100.0 * killed_so_far as f64 / verdicts.len() as f64,
            t.elapsed().as_secs_f64()
        );
    }
    let wall = t.elapsed().as_secs_f64();

    let killed = verdicts.iter().filter(|v| v.0).count();
    let kept = verdicts.len() - killed;
    let by_budget = verdicts.iter().filter(|v| v.2 == 1).count();
    let by_depth = verdicts.iter().filter(|v| v.2 == 2).count();
    let by_point = verdicts.iter().filter(|v| v.2 == 3).count();

    println!("---- GATE R1 ----");
    println!("input          : {}", verdicts.len());
    println!("CM-killed      : {} ({:.2}%)", killed, 100.0 * killed as f64 / verdicts.len() as f64);
    println!("kept (post-CM) : {} ({:.2}%)", kept, 100.0 * kept as f64 / verdicts.len() as f64);
    println!("  por presupuesto de nodos: {by_budget}");
    println!("  por tope de profundidad : {by_depth}");
    println!("  por punto factible      : {by_point}");
    println!("wall           : {wall:.1}s");
    println!(
        "referencia S–Ö s=6: 537230 → 20229 (3.8%); kill-criteria: kept > 100k o tiempo explota"
    );
    // resumen persistente (sobrevive al log)
    if let Some(path) = arg_val("--summary") {
        let json = format!(
            "{{\"input\":{},\"cm_killed\":{},\"kept\":{},\"by_budget\":{},\"by_depth\":{},\"by_point\":{},\"wall_s\":{:.1},\"max_nodes\":{},\"max_depth\":{},\"strength\":\"{}\"}}\n",
            verdicts.len(), killed, kept, by_budget, by_depth, by_point, wall,
            params.max_nodes, params.max_coord_depth, strength.as_str()
        );
        std::fs::write(&path, json).expect("no se pudo escribir el resumen");
        println!("resumen escrito en {path}");
    }
    if sample == 0 && kept > 100_000 {
        println!("*** KILL-CRITERIA R1 DISPARADO: kept > 100k ***");
        std::process::exit(2);
    }
}
