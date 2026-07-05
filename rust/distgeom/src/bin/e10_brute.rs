//! Verificación INDEPENDIENTE por fuerza bruta pura del conteo de clases de
//! 10-point 5-distance sets en L△.
//!
//! Método deliberadamente tonto (sin poda por distancias, sin truco lex-min):
//! enumera TODOS los C(36,9) ≈ 9.4·10⁷ subconjuntos de 9 puntos del anillo
//! {0 < N(p) ≤ 9} y les agrega el origen (todo conjunto con diámetro² ≤ 9
//! tiene un representante trasladado así, porque cada punto dista ≤ 3 de
//! cualquier otro). En cada hoja cuenta las distancias² distintas de los 45
//! pares vía tabla precalculada + bitmask; si son exactamente 5, canoniza.
//!
//! Debe reproducir exactamente las clases con diámetro² ≤ 9 de e10_search
//! (que son todas: la búsqueda con max_norm=100 no halló ninguna otra).

use distgeom::lattice::{canonical_similarity, norm, search_k_distance, P};
use std::collections::HashSet;

fn main() {
    // candidatos: anillo 0 < N ≤ 9 (36 puntos) — orden determinista
    let mut ring: Vec<P> = Vec::new();
    for a in -3i64..=3 {
        for b in -3i64..=3 {
            let p = (a, b);
            let n = norm(p);
            if n > 0 && n <= 9 {
                ring.push(p);
            }
        }
    }
    ring.sort_unstable();
    assert_eq!(ring.len(), 36);

    // tabla de distancias²: idx 0 = origen, idx i+1 = ring[i]
    let mut pts: Vec<P> = vec![(0, 0)];
    pts.extend_from_slice(&ring);
    let m = pts.len();
    let mut table = vec![vec![0u64; m]; m]; // bit k = distancia² k (≤ 36)
    for i in 0..m {
        for j in 0..m {
            let d = norm((pts[i].0 - pts[j].0, pts[i].1 - pts[j].1));
            assert!(d <= 36);
            table[i][j] = 1u64 << d;
        }
    }

    struct Ctx<'a> {
        m: usize,
        table: &'a [Vec<u64>],
        pts: &'a [P],
        idx: [usize; 10],
        found: HashSet<Vec<P>>,
        n_sets: u64,
        leaves: u64,
    }

    // enumeración de combinaciones de 9 índices de 1..=36 (idx 0 = origen fijo)
    fn rec(ctx: &mut Ctx, depth: usize, start: usize) {
        if depth == 10 {
            ctx.leaves += 1;
            let mut mask: u64 = 0;
            for a in 0..10 {
                for b in (a + 1)..10 {
                    mask |= ctx.table[ctx.idx[a]][ctx.idx[b]];
                }
            }
            if mask.count_ones() == 5 {
                ctx.n_sets += 1;
                let set: Vec<P> = ctx.idx.iter().map(|&i| ctx.pts[i]).collect();
                let canon = canonical_similarity(&set);
                ctx.found.insert(canon);
            }
            return;
        }
        for i in start..ctx.m {
            if ctx.m - i < 10 - depth {
                break;
            }
            ctx.idx[depth] = i;
            rec(ctx, depth + 1, i + 1);
        }
    }
    let mut ctx = Ctx {
        m,
        table: &table,
        pts: &pts,
        idx: [0usize; 10],
        found: HashSet::new(),
        n_sets: 0,
        leaves: 0,
    };
    rec(&mut ctx, 1, 1);
    let (found, n_sets, leaves) = (ctx.found, ctx.n_sets, ctx.leaves);

    println!("hojas evaluadas: {leaves}");
    println!("subconjuntos con exactamente 5 distancias: {n_sets}");
    println!("clases de similitud (fuerza bruta): {}", found.len());

    // comparación con la búsqueda con poda
    let classes = search_k_distance(10, 5, 100);
    let search_set: HashSet<Vec<P>> = classes.iter().map(|c| c.points.clone()).collect();
    println!(
        "clases de similitud (búsqueda con poda, M=100): {}",
        search_set.len()
    );
    println!("¿coinciden exactamente?: {}", found == search_set);
    if found != search_set {
        for c in found.difference(&search_set) {
            println!("  solo en fuerza bruta: {c:?}");
        }
        for c in search_set.difference(&found) {
            println!("  solo en búsqueda: {c:?}");
        }
        std::process::exit(1);
    }
}
