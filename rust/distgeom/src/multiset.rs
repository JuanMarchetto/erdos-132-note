//! Multiset de distancias al cuadrado y vector de multiplicidades.

use crate::point::Point;
use crate::quadext::QuadExt;

/// Multiset de distancias² de un conjunto de puntos:
/// pares `(distancia², multiplicidad)`, ordenados por multiplicidad
/// descendente (con desempate estable por orden de aparición).
///
/// # Panics
/// Si algún par de puntos coincide (distancia 0 no es una distancia del
/// conjunto: los puntos deben ser distintos).
pub fn sqdist_multiset(points: &[Point]) -> Vec<(QuadExt, usize)> {
    let mut ms: Vec<(QuadExt, usize)> = Vec::new();
    for i in 0..points.len() {
        for j in (i + 1)..points.len() {
            let d2 = points[i].sqdist(&points[j]);
            assert!(!d2.is_zero(), "puntos repetidos en el conjunto ({i}, {j})");
            push_dist(&mut ms, d2);
        }
    }
    sort_by_multiplicity(&mut ms);
    ms
}

/// Igual que [`sqdist_multiset`] pero desde una matriz simétrica de
/// distancias² (para configuraciones sin coordenadas en una sola
/// extensión cuadrática, p.ej. el pentágono regular).
///
/// # Panics
/// Si la matriz no es cuadrada, no es simétrica, la diagonal no es 0,
/// o hay una distancia 0 fuera de la diagonal.
pub fn sqdist_multiset_from_matrix(m: &[Vec<QuadExt>]) -> Vec<(QuadExt, usize)> {
    let n = m.len();
    for (i, row) in m.iter().enumerate() {
        assert_eq!(row.len(), n, "matriz no cuadrada (fila {i})");
        assert!(m[i][i].is_zero(), "diagonal no nula en ({i},{i})");
    }
    let mut ms: Vec<(QuadExt, usize)> = Vec::new();
    for (i, row) in m.iter().enumerate() {
        for (j, d2) in row.iter().enumerate().skip(i + 1) {
            assert_eq!(*d2, m[j][i], "matriz no simétrica en ({i},{j})");
            assert!(!d2.is_zero(), "distancia 0 fuera de la diagonal ({i},{j})");
            push_dist(&mut ms, d2.clone());
        }
    }
    sort_by_multiplicity(&mut ms);
    ms
}

/// Vector de multiplicidades (ordenado descendente).
pub fn multiplicity_vector(ms: &[(QuadExt, usize)]) -> Vec<usize> {
    let mut v: Vec<usize> = ms.iter().map(|(_, c)| *c).collect();
    v.sort_unstable_by(|a, b| b.cmp(a));
    v
}

fn push_dist(ms: &mut Vec<(QuadExt, usize)>, d2: QuadExt) {
    match ms.iter_mut().find(|(v, _)| *v == d2) {
        Some((_, c)) => *c += 1,
        None => ms.push((d2, 1)),
    }
}

fn sort_by_multiplicity(ms: &mut [(QuadExt, usize)]) {
    ms.sort_by(|a, b| b.1.cmp(&a.1));
}
