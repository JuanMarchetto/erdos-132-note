//! Certificación exacta por hoja de un nivel persistido (paso 3, E4 —
//! diseño `phase-c-design.md` §2.6; contrato §4, §9).
//!
//! ```text
//! e11_leafcert --dir <ruta> --level <N> [--jobs J]
//! ```
//!
//! Lee `<dir>/levels/level_NN.bin` (paso 2, `run::read_level_bin`),
//! certifica CADA hoja (`leafcert::certify_leaf`: solve → verify → cert
//! → perfil/ventanas) y persiste `<dir>/leafcerts/level_NN/leaf_*.json`
//! junto con `<dir>/leafcerts/level_NN.summary.json` (conteos realizable,
//! infeasible ["refutada por eliminación"], undecided ["sin veredicto"] y
//! sombras). Reanudable: una hoja con certificado válido en disco (mismo
//! formato + mismo `coloring_sha256`) se saltea — NUNCA se adivina un
//! veredicto.
//!
//! Corridas largas (presupuesto de máquina del proyecto):
//!
//! ```text
//! setsid nice -n 19 env RAYON_NUM_THREADS=12 \
//!   cargo run -p fewdist --release --features parallel --bin e11_leafcert -- \
//!   --dir ~/erdos/132/fewdist-runs/s5 --level 11 --jobs 12 \
//!   >> ~/erdos/132/fewdist-runs/s5/logs/leafcert.log 2>&1 &
//! ```

use std::path::Path;
use std::process::ExitCode;

use fewdist::leafcert::{certify_level, LeafOpts};
use fewdist::run::read_level_bin;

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
    let Some(level_str) = arg_val(&args, "--level") else {
        eprintln!("falta --level <N>");
        return ExitCode::FAILURE;
    };
    let level: usize = match level_str.parse() {
        Ok(n) => n,
        Err(_) => {
            eprintln!("--level inválido: {level_str}");
            return ExitCode::FAILURE;
        }
    };

    #[cfg(feature = "parallel")]
    {
        let threads: usize = arg_val(&args, "--jobs").map_or_else(
            || {
                std::thread::available_parallelism()
                    .map(|x| x.get())
                    .unwrap_or(1)
                    .min(12)
            },
            |v| v.parse().unwrap_or(1).min(12),
        );
        if std::env::var_os("RAYON_NUM_THREADS").is_none() {
            let _ = rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build_global();
        }
    }

    let level_bin = Path::new(&dir)
        .join("levels")
        .join(format!("level_{level:02}.bin"));
    let lf = match read_level_bin(&level_bin) {
        Ok(lf) => lf,
        Err(e) => {
            eprintln!("no se pudo leer {}: {e}", level_bin.display());
            return ExitCode::FAILURE;
        }
    };
    println!(
        "e11_leafcert: nivel {} ({} hojas, s={}, sha256={})",
        lf.n,
        lf.colorings.len(),
        lf.s,
        &lf.sha256_hex[..16],
    );

    let opts = LeafOpts::default();
    let summary = match certify_level(Path::new(&dir), &lf, &opts) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error certificando nivel {level}: {e}");
            return ExitCode::FAILURE;
        }
    };

    println!(
        "nivel {}: total={} realizable={} infeasible={} undecided={} shadows={} (reanudadas={} computadas={})",
        summary.level_n,
        summary.total,
        summary.realizable,
        summary.infeasible,
        summary.undecided,
        summary.shadows,
        summary.resumed,
        summary.computed,
    );

    // `certify_level` ya persistió el summary (escritura atómica,
    // contrato §4.7): el bin sólo orquesta, no re-escribe artefactos.
    if summary.undecided > 0 {
        eprintln!(
            "AVISO: {} hoja(s) sin veredicto (cola manual) en nivel {}",
            summary.undecided, summary.level_n
        );
    }

    ExitCode::SUCCESS
}
