//! Orderly generation (diseño §2.3) — regresión obligatoria contra los
//! conteos de candidate graphs de Szöllősi–Östergård Table 3 (fila s=5,
//! validada en el microbenchmark del diseño, Apéndice A.1):
//! n=3: 3, n=4: 24, n=5: 956, n=6: 370438.
//!
//! El test de n=6 está #[ignore] (tarda minutos en debug); correrlo con
//! `nice -n 19 cargo test -p fewdist --release -- --ignored`
//! (ver README del crate).

use std::collections::HashSet;

use fewdist::canon::is_canonical;
use fewdist::colorgraph::{num_edges, Coloring};
use fewdist::filters::geometric_filters;
use fewdist::orderly::{generate, next_level};

#[test]
fn table3_s5_n3_to_n5() {
    let levels = generate(5, 5, &[]);
    // levels[i] = nivel n = i + 2
    assert_eq!(levels[0].len(), 1); // K2
    assert_eq!(levels[1].len(), 3); // S–Ö Table 3
    assert_eq!(levels[2].len(), 24); // S–Ö Table 3
    assert_eq!(levels[3].len(), 956); // S–Ö Table 3
}

#[test]
#[ignore = "lento en debug: correr con cargo test --release -- --ignored"]
fn table3_s5_n6() {
    let levels = generate(5, 6, &[]);
    assert_eq!(levels[4].len(), 370_438); // S–Ö Table 3
}

#[test]
fn filtered_chain_matches_design_benchmark_n4_n5() {
    // Apéndice A.2 del diseño: generación con filtros inline
    // n=4: 23, n=5: 916 (cadena filtrada consistente).
    let filters = geometric_filters();
    let levels = generate(5, 5, &filters);
    assert_eq!(levels[2].len(), 23);
    assert_eq!(levels[3].len(), 916);
}

#[test]
#[ignore = "lento en debug: correr con cargo test --release -- --ignored"]
fn filtered_chain_matches_design_benchmark_n6() {
    // Apéndice A.2 del diseño: n=6 con los tres filtros = 349769.
    let filters = geometric_filters();
    let levels = generate(5, 6, &filters);
    assert_eq!(levels[4].len(), 349_769);
}

/// Enumeración cruda independiente: {v ∈ {0..s-1}^C(n,2) : is_canonical(v)}.
fn raw_canonical_set(s: u8, n: usize) -> HashSet<Vec<u8>> {
    let m = num_edges(n);
    let total = (s as u64).pow(m as u32);
    let mut out = HashSet::new();
    for code in 0..total {
        let mut v = vec![0u8; m];
        let mut c = code;
        for x in v.iter_mut() {
            *x = (c % s as u64) as u8;
            c /= s as u64;
        }
        let g = Coloring::from_vec(n, v);
        if is_canonical(&g) {
            out.insert(g.vec().to_vec());
        }
    }
    out
}

#[test]
fn orderly_equals_raw_enumeration_s5_n4() {
    // V1-lite del diseño §3: conteo (y conjunto) independiente por
    // enumeración cruda de s^C(n,2) colorings.
    let raw = raw_canonical_set(5, 4);
    let levels = generate(5, 4, &[]);
    let orderly: HashSet<Vec<u8>> = levels[2].iter().map(|g| g.vec().to_vec()).collect();
    assert_eq!(raw.len(), 24);
    assert_eq!(raw, orderly);
}

#[test]
fn orderly_equals_raw_enumeration_s3_n5() {
    let raw = raw_canonical_set(3, 5);
    let levels = generate(3, 5, &[]);
    let orderly: HashSet<Vec<u8>> = levels[3].iter().map(|g| g.vec().to_vec()).collect();
    assert_eq!(raw, orderly);
}

#[test]
fn levels_are_sorted_canonical_and_prefix_closed() {
    // Determinismo: salida ordenada lex; invariante orderly: el prefijo
    // (borrar el último vértice) de un canónico es canónico y está en el
    // nivel anterior.
    let levels = generate(5, 5, &[]);
    for (idx, level) in levels.iter().enumerate() {
        let n = idx + 2;
        for w in level.windows(2) {
            assert!(w[0].vec() < w[1].vec(), "nivel n={n} no ordenado");
        }
        for g in level {
            assert!(is_canonical(g));
            assert_eq!(g.n(), n);
        }
        if idx > 0 {
            let prev: HashSet<&[u8]> = levels[idx - 1].iter().map(|g| g.vec()).collect();
            for g in level {
                let parent = &g.vec()[..num_edges(n - 1)];
                assert!(prev.contains(parent), "prefijo faltante en n={}", n - 1);
            }
        }
    }
}

#[test]
fn next_level_from_single_parent_is_deterministic() {
    let root = vec![Coloring::single_edge()];
    let a = next_level(&root, 5, &[]);
    let b = next_level(&root, 5, &[]);
    assert_eq!(a, b);
    assert_eq!(a.len(), 3);
}
