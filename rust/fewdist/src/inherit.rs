//! Herencia E2 (diseño §2.5/§2.9; S–Ö Lemma 7 (=3.2)): toda submatriz
//! principal de una matriz de rango ≤ d tiene rango ≤ d ⇒ las `n`
//! borraduras de vértice de un candidato de nivel `n`, canonizadas,
//! deben estar TODAS en el nivel `n−1` sobreviviente. Transfiere gratis
//! la poda algebraica (E3) del nivel anterior y corre ANTES que el B&B.
//!
//! Soundness: si el candidato fuese realizable, cada borradura sería
//! realizable (subconjunto de puntos), pasaría todos los filtros sound
//! del nivel `n−1` y estaría en el nivel persistido. La borradura del
//! último vértice es el prefijo (invariante orderly) — se chequea igual
//! (paranoia barata; con reanudación desde disco no cuesta nada).

use std::collections::HashSet;

use crate::canon::canonical_form_fast;
use crate::colorgraph::{num_edges, Coloring};

/// Coloring inducido al borrar el vértice `v` (colores SIN renormalizar
/// por primera aparición; la canonización posterior lo hace).
pub fn vertex_deletion(g: &Coloring, v: usize) -> Coloring {
    let n = g.n();
    assert!(n >= 3, "borrar de n < 3 no deja coloring");
    assert!(v < n);
    let verts: Vec<usize> = (0..n).filter(|&x| x != v).collect();
    let mut vec = Vec::with_capacity(num_edges(n - 1));
    for i in 1..(n - 1) {
        for j in 0..i {
            vec.push(g.color(verts[i], verts[j]));
        }
    }
    Coloring::from_vec(n - 1, vec)
}

/// Test E2: las `n` borraduras canonizadas ∈ `prev` (vecs canónicos del
/// nivel `n−1` sobreviviente). `false` ⇒ podar el candidato.
pub fn inheritance_ok(g: &Coloring, prev: &HashSet<Vec<u8>>) -> bool {
    (0..g.n()).all(|v| {
        let del = canonical_form_fast(&vertex_deletion(g, v));
        prev.contains(del.vec())
    })
}
