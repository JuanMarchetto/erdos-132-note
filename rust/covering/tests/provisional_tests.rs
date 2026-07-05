//! Smoke tests de la capa PROVISIONAL sobre g(n).
//!
//! OJO: acá NO se afirma nada sobre g(n) (semántica en verificación,
//! ver /home/marche/erdos/708/math/definition.md). Solo se testea la
//! agregación "peor offset" del problema interno, que es inequívoca.

use covering::provisional::worst_min_cover_over_offsets;

/// Para A={2,3} fijo, el peor min|B| sobre offsets 1..=30 es 2
/// (p.ej. I={7,8,9} necesita 2; ningún offset necesita 3 porque todo
/// intervalo de 3 consecutivos tiene un múltiplo de 3 y un par).
#[test]
fn worst_offset_for_fixed_a_2_3() {
    let worst = worst_min_cover_over_offsets(&[2, 3], (1..=30u128).collect());
    assert_eq!(worst, Some(2));
}

/// A={2,2} tiene offsets infactibles (I={5,6}) → None se propaga.
#[test]
fn infeasible_offset_propagates_none() {
    let worst = worst_min_cover_over_offsets(&[2, 2], (1..=10u128).collect());
    assert_eq!(worst, None);
}
