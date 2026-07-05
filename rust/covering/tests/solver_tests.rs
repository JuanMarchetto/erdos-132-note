//! Tests del solver exacto min|B| (problema interno (A, I) → min|B|).
//!
//! Instancias diminutas verificables a mano + comparación contra fuerza bruta
//! sobre todos los subconjuntos del intervalo.

use covering::instance::Instance;
use covering::solver::{brute_force_min_cover, min_cover};

/// A={2,3}, I={5,6,7}: 6 es divisible por 6 → min|B| = 1.
#[test]
fn single_element_suffices() {
    let inst = Instance::new(vec![2, 3], 5);
    let cover = min_cover(&inst).expect("factible");
    assert_eq!(cover.elements.len(), 1);
    assert_eq!(cover.elements, vec![6]);
}

/// A={2,3}, I={7,8,9}: ningún elemento es divisible por 6;
/// {8,9} funciona → min|B| = 2.
#[test]
fn two_elements_needed() {
    let inst = Instance::new(vec![2, 3], 7);
    let cover = min_cover(&inst).expect("factible");
    assert_eq!(cover.elements.len(), 2);
    // verificar que el cover devuelto realmente cubre
    assert!(inst.covers(&cover.elements));
}

/// A={4,6}: prod = 24 = 2^3 · 3. I = {7,...,12} (len = max(A) = 6).
/// Ningún elemento solo (12 = 2^2·3 no alcanza); {8,9} sí → min = 2.
#[test]
fn valuation_vectors_not_divisibility() {
    let inst = Instance::new(vec![4, 6], 7);
    let cover = min_cover(&inst).expect("factible");
    assert_eq!(cover.elements.len(), 2);
    assert!(inst.covers(&cover.elements));
}

/// A={2}: I={2,3} → basta {2}. I={3,4} → basta {4}.
#[test]
fn trivial_single_prime() {
    let inst = Instance::new(vec![2], 2);
    assert_eq!(min_cover(&inst).unwrap().elements.len(), 1);
    let inst = Instance::new(vec![2], 3);
    let c = min_cover(&inst).unwrap();
    assert_eq!(c.elements, vec![4]);
}

/// Instancia infactible: A={8}, I={9,...,16}? 16 = 2^4 ≥ 2^3, factible.
/// Infactible de verdad: A={16}, I empieza en 17: {17..32} contiene 32=2^5 ≥ 2^4...
/// Para forzar infactibilidad usamos A={2,2,2,2,2,...} no: la suma de v_2 en un
/// intervalo de longitud 2 que no contiene múltiplos de 4 puede ser 1 < 2.
/// A={2,2} tiene len=2; I={5,6}: v_2 total = 1 < 2 → infactible.
#[test]
fn infeasible_instance_returns_none() {
    let inst = Instance::new(vec![2, 2], 5); // I = {5, 6}, target v_2 = 2
    assert!(min_cover(&inst).is_none());
}

/// Fuerza bruta vs branch-and-bound en una batería de instancias chicas.
#[test]
fn branch_and_bound_matches_brute_force() {
    let a_sets: Vec<Vec<u64>> = vec![
        vec![2, 3],
        vec![4, 6],
        vec![2, 9],
        vec![8, 3],
        vec![6, 10],
        vec![12, 5],
        vec![4, 4, 3],
        vec![2, 3, 5],
        vec![9, 8, 5],
    ];
    for a in &a_sets {
        for start in 1u128..=40 {
            let inst = Instance::new(a.clone(), start);
            let bb = min_cover(&inst).map(|c| c.elements.len());
            let bf = brute_force_min_cover(&inst);
            assert_eq!(
                bb, bf,
                "discrepancia B&B vs brute force en A={a:?}, start={start}"
            );
            if let Some(c) = min_cover(&inst) {
                assert!(
                    inst.covers(&c.elements),
                    "cover inválido A={a:?} start={start}"
                );
            }
        }
    }
}

/// El cover devuelto usa solo elementos del intervalo, sin repetidos.
#[test]
fn cover_elements_are_valid_interval_members() {
    let inst = Instance::new(vec![6, 10, 15], 91);
    if let Some(c) = min_cover(&inst) {
        let len = inst.interval_len() as u128;
        let mut seen = std::collections::HashSet::new();
        for &e in &c.elements {
            assert!(e >= inst.start && e < inst.start + len);
            assert!(seen.insert(e), "elemento repetido {e}");
        }
        assert!(inst.covers(&c.elements));
    }
}
