//! Configuraciones exactas de referencia.

use crate::quadext::QuadExt;

/// Matriz de distancias² del pentágono regular con circunradio 1.
///
/// Lado² = `(5-√5)/2`, diagonal² = `(5+√5)/2`, ambos en `Q(√5)`
/// (de `d²(j,k) = 2 - 2cos(2π(j-k)/5)`, con `cos 72° = (√5-1)/4` y
/// `cos 144° = -(√5+1)/4`).
///
/// Se entrega como matriz porque el pentágono regular NO admite
/// coordenadas planas en `Q(√5)`: el área `(1/4)√(25+10√5)` no está en
/// `Q(√5)`, y el área de un triángulo es polinomial en coordenadas 2D.
pub fn regular_pentagon_sqdist_matrix() -> Vec<Vec<QuadExt>> {
    let zero = QuadExt::from_ratio(0, 1);
    let side_sq = QuadExt::new_quad(5, 2, -1, 2, 5); // (5 - √5)/2
    let diag_sq = QuadExt::new_quad(5, 2, 1, 2, 5); // (5 + √5)/2
    (0..5i32)
        .map(|i| {
            (0..5i32)
                .map(|j| match (i - j).rem_euclid(5) {
                    0 => zero.clone(),
                    1 | 4 => side_sq.clone(),
                    _ => diag_sq.clone(),
                })
                .collect()
        })
        .collect()
}
