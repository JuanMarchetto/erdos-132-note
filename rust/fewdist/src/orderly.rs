//! Orderly generation (diseño §2.3): enumeración isomorph-free de
//! edge-colorings de Kₙ en ≤ s colores, nivel a nivel.
//!
//! **Invariante orderly** ("el prefijo de un canónico es canónico"):
//! sea `g` canónico de nivel `n` y `g'` su prefijo (borrar el vértice
//! `n−1`). Si una permutación `σ ∈ S_{n−1}` con recoloreo por primera
//! aparición diera `vec(σ(g')) < vec(g')`, entonces `σ` extendida con
//! `σ(n−1) = n−1` daría `vec(σ̂(g)) < vec(g)` — porque el vec de `g`
//! empieza con el vec de `g'` y el recoloreo por primera aparición del
//! prefijo no depende de las aristas posteriores. Contradice la
//! canonicidad de `g`. ∎
//!
//! Por lo tanto todo canónico de nivel `n` se obtiene extendiendo un
//! (único) canónico de nivel `n−1`, y la enumeración por niveles es
//! completa y sin duplicados.
//!
//! Los filtros hereditarios (§2.4) conviven con el esquema: el prefijo
//! de un canónico que pasa filtros también pasa (subconjunto inducido),
//! así que generar desde padres filtrados no pierde nada.
//!
//! **Determinismo:** cada nivel se recolecta y se ordena lex; la salida
//! es idéntica con 1 thread o con N (feature `parallel`).

use crate::canon::is_canonical;
use crate::colorgraph::{Coloring, MAX_S};
use crate::filters::{passes_all, Filter};

#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// Hijos canónicos (y que pasan los filtros) de un padre canónico:
/// backtracking sobre el vector de colores del vértice nuevo con poda
/// de primera aparición (color `c` solo si `c ≤ max_usado + 1`).
pub fn children(parent: &Coloring, s: usize, filters: &[Box<dyn Filter>]) -> Vec<Coloring> {
    children_with(parent, s, filters, &is_canonical)
}

/// Igual que [`children`] pero con el test de canonicidad enchufable
/// (`canon::is_canonical` de referencia o `canon::is_canonical_fast`;
/// V1 garantiza que coinciden — la salida es idéntica).
pub fn children_with(
    parent: &Coloring,
    s: usize,
    filters: &[Box<dyn Filter>],
    is_canon: &(dyn Fn(&Coloring) -> bool + Sync),
) -> Vec<Coloring> {
    assert!((1..=MAX_S).contains(&s), "s fuera de rango: {s}");
    let n = parent.n() + 1;
    let m_new = n - 1;
    let maxc_parent = *parent.vec().iter().max().unwrap();
    let mut out = Vec::new();
    let mut cv = vec![0u8; m_new];
    rec(parent, s as u8, maxc_parent, &mut cv, 0, filters, is_canon, &mut out);
    out
}

#[allow(clippy::too_many_arguments)]
fn rec(
    parent: &Coloring,
    s: u8,
    maxc_parent: u8,
    cv: &mut [u8],
    depth: usize,
    filters: &[Box<dyn Filter>],
    is_canon: &(dyn Fn(&Coloring) -> bool + Sync),
    out: &mut Vec<Coloring>,
) {
    let m_new = cv.len();
    let maxc_so_far = maxc_parent.max(cv[..depth].iter().copied().max().unwrap_or(0));
    // primera aparición: no saltear colores nuevos
    let cmax = s.min(maxc_so_far + 2);
    for c in 0..cmax {
        cv[depth] = c;
        if depth + 1 < m_new {
            rec(parent, s, maxc_parent, cv, depth + 1, filters, is_canon, out);
        } else {
            let mut v = Vec::with_capacity(parent.vec().len() + m_new);
            v.extend_from_slice(parent.vec());
            v.extend_from_slice(cv);
            let child = Coloring::from_vec(parent.n() + 1, v);
            // filtros primero (baratos), canonicidad después (cara)
            if passes_all(&child, filters) && is_canon(&child) {
                out.push(child);
            }
        }
    }
}

/// Nivel `n+1` completo desde el nivel `n` (recolectado y ordenado lex).
pub fn next_level(parents: &[Coloring], s: usize, filters: &[Box<dyn Filter>]) -> Vec<Coloring> {
    #[cfg(feature = "parallel")]
    let chunks: Vec<Vec<Coloring>> = parents
        .par_iter()
        .map(|p| children(p, s, filters))
        .collect();
    #[cfg(not(feature = "parallel"))]
    let chunks: Vec<Vec<Coloring>> = parents.iter().map(|p| children(p, s, filters)).collect();

    let mut level: Vec<Coloring> = chunks.into_iter().flatten().collect();
    // Determinismo garantizado por contrato (con el orden actual de
    // padres ya sale ordenado; el sort lo hace incondicional).
    level.sort_unstable();
    level
}

/// Niveles `n = 2..=n_max` (índice 0 = K₂). Filtros aplicados inline en
/// cada nivel; para la regresión S–Ö Table 3 pasar `&[]`.
pub fn generate(s: usize, n_max: usize, filters: &[Box<dyn Filter>]) -> Vec<Vec<Coloring>> {
    assert!(n_max >= 2);
    let mut levels = vec![vec![Coloring::single_edge()]];
    for _ in 3..=n_max {
        let next = next_level(levels.last().unwrap(), s, filters);
        levels.push(next);
    }
    levels
}
