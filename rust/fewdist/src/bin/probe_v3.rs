//! Sonda de diagnóstico del filtro E3 sobre la cadena s=3 (V3):
//! ¿qué retiene el B&B en los niveles 6 y 7, y por qué?
//!
//! Uso: `cargo run -p fewdist --release --bin probe_v3 -- [--strength cm6]`

use fewdist::bnb::{cm_feasible, BnbParams, UnknownReason, Verdict};
use fewdist::cm::{cm_system_with, CmStrength};
use fewdist::run::{advance_level, PipelineConfig};
use fewdist::Coloring;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let inspect = args.iter().any(|a| a == "--inspect");
    let strength = match args
        .iter()
        .position(|a| a == "--strength")
        .and_then(|i| args.get(i + 1))
        .map(|s| s.as_str())
    {
        None | Some("cm5") => CmStrength::Cm5,
        Some("cm4") => CmStrength::Cm4,
        Some("cm6") => CmStrength::Cm6,
        _ => panic!("--strength cm4|cm5|cm6"),
    };
    let cfg = PipelineConfig {
        s: 3,
        geometric_filters: true,
        twin_filter: true,
        inheritance: true,
        cm: Some(BnbParams {
            max_nodes: 100_000,
            max_coord_depth: 30,
        }),
        cm_strength: strength,
    };
    let mut level = vec![Coloring::single_edge()];
    for n in 3..=8 {
        let (next, r) = advance_level(&level, &cfg, None);
        println!(
            "n={n}: e1={} e2k={} cmk={} kept={}",
            r.e1_kept, r.e2_killed, r.cm_killed, r.kept
        );
        level = next;
        if !inspect || n < 6 {
            continue;
        }
        // examinar supervivientes con presupuesto grande
        let big = BnbParams {
            max_nodes: 2_000_000,
            max_coord_depth: 40,
        };
        let mut by_reason = [0usize; 3];
        let mut extra_killed = 0;
        let mut samples = Vec::new();
        for g in &level {
            let sys = cm_system_with(g, strength);
            match cm_feasible(&sys, &big) {
                Verdict::Infeasible(_) => extra_killed += 1,
                Verdict::Unknown(info) => {
                    let idx = match info.reason {
                        UnknownReason::NodeBudget => 0,
                        UnknownReason::DepthCap => 1,
                        UnknownReason::FeasiblePoint => 2,
                    };
                    by_reason[idx] += 1;
                    if samples.len() < 12 {
                        samples.push((g.vec().to_vec(), info));
                    }
                }
            }
        }
        println!(
            "  presupuesto x100: extra_killed={extra_killed}, budget={}, depthcap={}, point={}",
            by_reason[0], by_reason[1], by_reason[2]
        );
        for (vec, info) in &samples {
            let d = info.d;
            let boxes: Vec<String> = info
                .lo
                .iter()
                .zip(&info.hi)
                .map(|(l, h)| format!("[{l}/{den},{h}/{den}]", den = 1u64 << d))
                .collect();
            println!(
                "    {:?} razon={:?} nodos={} caja={}",
                vec,
                info.reason,
                info.nodes_used,
                boxes.join(" ")
            );
        }
    }
}
