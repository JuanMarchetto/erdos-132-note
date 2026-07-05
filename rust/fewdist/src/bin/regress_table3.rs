//! Regresión S–Ö Table 3 (fila s=5) con timing: conteos de candidate
//! graphs para n = 3..6. Uso:
//!
//! ```text
//! RAYON_NUM_THREADS=12 nice -n 19 cargo run -p fewdist --release \
//!     --features parallel --bin regress_table3 [-- filt]
//! ```
//!
//! Con `filt` corre además la cadena con los tres filtros geométricos
//! inline (regresión contra el Apéndice A.2 del diseño).

use std::time::Instant;

use fewdist::filters::geometric_filters;
use fewdist::orderly::next_level;
use fewdist::Coloring;

const EXPECTED_PLAIN: [(usize, usize); 4] = [(3, 3), (4, 24), (5, 956), (6, 370_438)];
const EXPECTED_FILT: [(usize, usize); 4] = [(3, 3), (4, 23), (5, 916), (6, 349_769)];

fn main() {
    // Presupuesto de máquina del proyecto: máx 12 threads.
    #[cfg(feature = "parallel")]
    if std::env::var_os("RAYON_NUM_THREADS").is_none() {
        let n = std::thread::available_parallelism()
            .map(|x| x.get())
            .unwrap_or(1)
            .min(12);
        let _ = rayon::ThreadPoolBuilder::new()
            .num_threads(n)
            .build_global();
    }

    let filtered = std::env::args().any(|a| a == "filt");
    let filters = if filtered {
        geometric_filters()
    } else {
        Vec::new()
    };
    let expected = if filtered {
        EXPECTED_FILT
    } else {
        EXPECTED_PLAIN
    };

    println!(
        "regresión S–Ö Table 3, s=5{}",
        if filtered {
            " + filtros geométricos"
        } else {
            ""
        }
    );
    let t_total = Instant::now();
    let mut level = vec![Coloring::single_edge()];
    let mut ok = true;
    for (n, want) in expected {
        let t = Instant::now();
        level = next_level(&level, 5, &filters);
        let got = level.len();
        let status = if got == want { "OK" } else { "FALLO" };
        ok &= got == want;
        println!(
            "n={n}: {got} canónicos (esperado {want}) [{status}] en {:.2}s",
            t.elapsed().as_secs_f64()
        );
    }
    println!("total: {:.2}s", t_total.elapsed().as_secs_f64());
    if !ok {
        std::process::exit(1);
    }
}
