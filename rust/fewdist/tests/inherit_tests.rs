//! Tests de la herencia E2 (`inherit`).

use std::collections::HashSet;

use fewdist::colorgraph::Coloring;
use fewdist::filters::geometric_filters;
use fewdist::inherit::{inheritance_ok, vertex_deletion};
use fewdist::orderly::generate;

#[test]
fn vertex_deletion_shapes_and_prefix() {
    // borrar el último vértice = prefijo del vec
    let g = Coloring::from_vec(4, vec![0, 1, 2, 1, 0, 2]);
    let del_last = vertex_deletion(&g, 3);
    assert_eq!(del_last.vec(), &g.vec()[..3]);
    // borrar el vértice 0 de K3 (0,1,2 colores): quedan aristas (2,1)
    let g3 = Coloring::from_vec(3, vec![0, 1, 2]);
    let d0 = vertex_deletion(&g3, 0);
    assert_eq!(d0.n(), 2);
    assert_eq!(d0.vec(), &[2]); // color de la arista (2,1) original
}

#[test]
fn deletion_color_counts_are_preserved() {
    // conteo de colores de la borradura = conteo original menos el
    // grado por color del vértice borrado
    let g = Coloring::from_vec(5, vec![0, 1, 1, 2, 0, 1, 0, 2, 1, 0]);
    for v in 0..5 {
        let del = vertex_deletion(&g, v);
        let mut cnt = [0i32; 8];
        for &c in g.vec() {
            cnt[c as usize] += 1;
        }
        for u in 0..5 {
            if u != v {
                cnt[g.color(u, v) as usize] -= 1;
            }
        }
        let mut cnt_del = [0i32; 8];
        for &c in del.vec() {
            cnt_del[c as usize] += 1;
        }
        assert_eq!(cnt, cnt_del, "v={v}");
    }
}

#[test]
fn full_levels_are_inheritance_closed() {
    // niveles completos (sin CM): toda borradura canonizada de un
    // canónico de nivel n está en el nivel n−1 — cierre por herencia
    // del árbol completo (con y sin filtros: son hereditarios)
    for filters in [vec![], geometric_filters()] {
        let levels = generate(5, 5, &filters); // n=6 sería lento en debug
        let l4: HashSet<Vec<u8>> = levels[2].iter().map(|g| g.vec().to_vec()).collect();
        for g in &levels[3] {
            assert!(inheritance_ok(g, &l4), "herencia rota en n=5: {:?}", g.vec());
        }
    }
}

#[test]
fn inheritance_prunes_when_prev_level_is_reduced() {
    // si al nivel anterior le falta una borradura, E2 poda
    let levels = generate(5, 5, &[]);
    let g = &levels[3][100]; // un canónico cualquiera de n=5
    let mut prev: HashSet<Vec<u8>> = levels[2].iter().map(|x| x.vec().to_vec()).collect();
    assert!(inheritance_ok(g, &prev));
    // sacar el prefijo (que es una de las borraduras canonizadas)
    let pref = g.vec()[..fewdist::colorgraph::num_edges(4)].to_vec();
    prev.remove(&pref);
    assert!(!inheritance_ok(g, &prev));
}
