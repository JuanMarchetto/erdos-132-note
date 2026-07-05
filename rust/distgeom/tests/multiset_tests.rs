//! Tests del multiset de distancias al cuadrado y su vector de multiplicidades.

use distgeom::multiset::{multiplicity_vector, sqdist_multiset, sqdist_multiset_from_matrix};
use distgeom::point::Point;
use distgeom::quadext::QuadExt;
use distgeom::regular::regular_pentagon_sqdist_matrix;

fn q(n: i64, d: i64) -> QuadExt {
    QuadExt::from_ratio(n, d)
}

/// Triángulo equilátero de lado 1, coordenadas en Q(√3):
/// (0,0), (1,0), (1/2, (1/2)√3). Una sola distancia², multiplicidad 3.
#[test]
fn equilateral_triangle() {
    let sqrt3_half = QuadExt::new_quad(0, 1, 1, 2, 3); // 0 + (1/2)√3
    let pts = vec![
        Point::new(vec![q(0, 1), q(0, 1)]),
        Point::new(vec![q(1, 1), q(0, 1)]),
        Point::new(vec![q(1, 2), sqrt3_half]),
    ];
    let ms = sqdist_multiset(&pts);
    assert_eq!(ms.len(), 1, "una sola distancia²");
    assert_eq!(ms[0].0, q(1, 1), "distancia² = 1");
    assert_eq!(multiplicity_vector(&ms), vec![3]);
}

/// Cuadrado unitario: distancias² {1 (x4), 2 (x2)} → vector (4, 2).
#[test]
fn unit_square() {
    let pts = vec![
        Point::new(vec![q(0, 1), q(0, 1)]),
        Point::new(vec![q(1, 1), q(0, 1)]),
        Point::new(vec![q(1, 1), q(1, 1)]),
        Point::new(vec![q(0, 1), q(1, 1)]),
    ];
    let ms = sqdist_multiset(&pts);
    assert_eq!(ms.len(), 2);
    assert_eq!(multiplicity_vector(&ms), vec![4, 2]);
    // el lado (mult 4) es 1, la diagonal (mult 2) es 2
    let side = ms.iter().find(|(_, m)| *m == 4).unwrap();
    let diag = ms.iter().find(|(_, m)| *m == 2).unwrap();
    assert_eq!(side.0, q(1, 1));
    assert_eq!(diag.0, q(2, 1));
}

/// Pentágono regular (circunradio 1): 2 distancias², vector (5, 5).
/// Lado² = (5-√5)/2, diagonal² = (5+√5)/2, ambas en Q(√5).
/// No existe embedding plano con coordenadas en Q(√5) (obstrucción por área),
/// así que el pentágono entra por su matriz exacta de distancias².
#[test]
fn regular_pentagon() {
    let m = regular_pentagon_sqdist_matrix();
    assert_eq!(m.len(), 5);
    let ms = sqdist_multiset_from_matrix(&m);
    assert_eq!(ms.len(), 2, "dos distancias²");
    assert_eq!(multiplicity_vector(&ms), vec![5, 5]);
    let side_sq = QuadExt::new_quad(5, 2, -1, 2, 5); // 5/2 - (1/2)√5
    let diag_sq = QuadExt::new_quad(5, 2, 1, 2, 5); // 5/2 + (1/2)√5
    assert!(ms.iter().any(|(v, c)| *v == side_sq && *c == 5));
    assert!(ms.iter().any(|(v, c)| *v == diag_sq && *c == 5));
}

/// Puntos colineales equiespaciados: {1,2,3} puntos → distancias² 1,1,4 → (2,1).
#[test]
fn collinear_three_points() {
    let pts = vec![
        Point::new(vec![q(0, 1)]),
        Point::new(vec![q(1, 1)]),
        Point::new(vec![q(2, 1)]),
    ];
    let ms = sqdist_multiset(&pts);
    assert_eq!(multiplicity_vector(&ms), vec![2, 1]);
}
