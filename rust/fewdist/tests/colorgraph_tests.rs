//! Representación del edge-coloring: orden del vec, índices y máscaras.

use fewdist::colorgraph::{eidx, num_edges, Coloring};

#[test]
fn eidx_matches_design_vec_order() {
    // Diseño §2.1: vec G = [G21, G31, G32, G41, ...] (1-based) =
    // pares (1,0), (2,0), (2,1), (3,0), (3,1), (3,2), ... (0-based).
    assert_eq!(eidx(1, 0), 0);
    assert_eq!(eidx(2, 0), 1);
    assert_eq!(eidx(2, 1), 2);
    assert_eq!(eidx(3, 0), 3);
    assert_eq!(eidx(3, 1), 4);
    assert_eq!(eidx(3, 2), 5);
    assert_eq!(num_edges(11), 55);
}

#[test]
fn coloring_roundtrip_and_color_lookup() {
    // K4 con vec [0,0,1,1,2,0]
    let g = Coloring::from_vec(4, vec![0, 0, 1, 1, 2, 0]);
    assert_eq!(g.n(), 4);
    assert_eq!(g.num_colors(), 3);
    assert_eq!(g.color(1, 0), 0);
    assert_eq!(g.color(0, 1), 0); // simétrico
    assert_eq!(g.color(2, 1), 1);
    assert_eq!(g.color(3, 1), 2);
    assert_eq!(g.color(3, 2), 0);
}

#[test]
fn single_edge_is_k2() {
    let g = Coloring::single_edge();
    assert_eq!(g.n(), 2);
    assert_eq!(g.vec(), &[0]);
    assert_eq!(g.num_colors(), 1);
}

#[test]
fn adj_masks_are_symmetric_and_partition_edges() {
    let g = Coloring::from_vec(4, vec![0, 0, 1, 1, 2, 0]);
    let adj = g.adj_masks();
    let n = g.n();
    let mut total = 0u32;
    for i in 0..n {
        for (c, mask) in adj[i].iter().enumerate() {
            assert_eq!(mask & (1 << i), 0, "sin lazos");
            for (j, adj_j) in adj.iter().enumerate() {
                if mask & (1 << j) != 0 {
                    assert_eq!(g.color(i, j) as usize, c);
                    assert_ne!(adj_j[c] & (1 << i), 0, "simetría");
                    total += 1;
                }
            }
        }
    }
    assert_eq!(total, 2 * num_edges(n) as u32);
}

#[test]
#[should_panic]
fn wrong_vec_length_panics() {
    let _ = Coloring::from_vec(4, vec![0, 0, 1]);
}
