//! Filtros combinatorios (diseño §1.1 / §2.4): casos mínimos construidos a
//! mano que separan cada filtro (cada uno rechaza SU obstrucción y las otras
//! dos la aceptan). La soundness sobre configuraciones realizables conocidas
//! está en `filter_soundness_tests.rs`.

use fewdist::colorgraph::Coloring;
use fewdist::filters::{passes, Concyclic, Filter, K23Free, K4Free};

fn edge_list_coloring(n: usize, edges_by_color: &[&[(usize, usize)]]) -> Coloring {
    let mut v = vec![u8::MAX; n * (n - 1) / 2];
    for (c, edges) in edges_by_color.iter().enumerate() {
        for &(a, b) in edges.iter() {
            let (hi, lo) = if a > b { (a, b) } else { (b, a) };
            let slot = &mut v[hi * (hi - 1) / 2 + lo];
            assert_eq!(*slot, u8::MAX, "arista repetida ({a},{b})");
            *slot = c as u8;
        }
    }
    assert!(v.iter().all(|&c| c != u8::MAX), "aristas sin colorear");
    Coloring::from_vec(n, v)
}

#[test]
fn monochromatic_k4_fails_only_k4free() {
    // K4 monocromático: 4 puntos mutuamente equidistantes no existen en R².
    let g = Coloring::from_vec(4, vec![0; 6]);
    assert!(!passes(&g, &K4Free));
    assert!(passes(&g, &K23Free));
    assert!(passes(&g, &Concyclic));
}

#[test]
fn monochromatic_k23_fails_only_k23free() {
    // K_{2,3} monocromático en clase 0: {0,1} × {2,3,4}; el resto clase 1.
    // Dos circunferencias del mismo radio se cortan en <= 2 puntos.
    let g = edge_list_coloring(
        5,
        &[
            &[(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],
            &[(0, 1), (2, 3), (2, 4), (3, 4)],
        ],
    );
    assert!(passes(&g, &K4Free));
    assert!(!passes(&g, &K23Free));
    assert!(passes(&g, &Concyclic));
}

#[test]
fn cocircular_degree_violation_fails_only_concyclic() {
    // N₀(v) = {u,a,b,c} en la circunferencia de centro v; u tiene 3 vecinos
    // de clase 1 dentro de N₀(v): una cuerda de longitud fija sale de cada
    // punto de una circunferencia hacia <= 2 puntos ⇒ imposible.
    // v=0, u=1, a=2, b=3, c=4.
    let g = edge_list_coloring(
        5,
        &[
            &[(0, 1), (0, 2), (0, 3), (0, 4)],
            &[(1, 2), (1, 3), (1, 4)],
            &[(2, 3), (2, 4), (3, 4)],
        ],
    );
    assert!(passes(&g, &K4Free));
    assert!(passes(&g, &K23Free));
    assert!(!passes(&g, &Concyclic));
}

#[test]
fn filters_are_hereditary_smoke() {
    // Condición del diseño §2.4 para convivir con orderly generation:
    // si el coloring completo pasa, todo subconjunto inducido pasa.
    // Chequeo puntual: prefijos (borrado del último vértice).
    let g = edge_list_coloring(
        5,
        &[
            &[(0, 1), (2, 3), (0, 4)],
            &[(0, 2), (1, 3), (1, 4)],
            &[(0, 3), (1, 2), (2, 4), (3, 4)],
        ],
    );
    let filters: [&dyn Filter; 3] = [&K4Free, &K23Free, &Concyclic];
    for f in filters {
        if passes(&g, f) {
            let prefix = Coloring::from_vec(4, g.vec()[..6].to_vec());
            assert!(passes(&prefix, f), "{} no hereditario", f.name());
        }
    }
}
