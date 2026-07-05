//! Representación de instancias del problema interno: `(A, I)`.
//!
//! `A` es un multiconjunto de enteros `>= 2`; el intervalo es
//! `I = {start, start+1, ..., start + max(A) - 1}`.

use crate::valuation::v_p_naive;
use std::collections::BTreeMap;

/// Instancia `(A, I)` del problema interno.
#[derive(Debug, Clone)]
pub struct Instance {
    /// Multiconjunto A (todos `>= 2`).
    pub a: Vec<u64>,
    /// Primer elemento del intervalo I (la longitud es `max(A)`).
    pub start: u128,
}

impl Instance {
    /// # Panics
    /// Si `a` es vacío, algún elemento es `< 2`, o `start == 0`.
    pub fn new(a: Vec<u64>, start: u128) -> Self {
        assert!(!a.is_empty(), "A no puede ser vacío");
        assert!(
            a.iter().all(|&x| x >= 2),
            "todo elemento de A debe ser >= 2"
        );
        assert!(start >= 1, "start debe ser >= 1");
        Instance { a, start }
    }

    /// Longitud del intervalo: `max(A)`.
    pub fn interval_len(&self) -> u64 {
        *self.a.iter().max().expect("A no vacío")
    }

    /// Vector objetivo de valuaciones: `p -> v_p(prod(A))`,
    /// restringido a los primos que dividen a algún elemento de A.
    pub fn target(&self) -> BTreeMap<u64, u32> {
        let mut t = BTreeMap::new();
        for &x in &self.a {
            for (p, e) in factorize_u64(x) {
                *t.entry(p).or_insert(0) += e;
            }
        }
        t
    }

    /// ¿`prod(A) | prod(elems)`? Chequeo exacto por valuaciones
    /// (referencia independiente del solver).
    pub fn covers(&self, elems: &[u128]) -> bool {
        self.target()
            .iter()
            .all(|(&p, &need)| elems.iter().map(|&e| v_p_naive(e, p)).sum::<u32>() >= need)
    }
}

/// Factorización por división de prueba (solo para los elementos de A,
/// que son chicos; el intervalo NUNCA se factoriza así).
pub fn factorize_u64(mut n: u64) -> Vec<(u64, u32)> {
    assert!(n >= 2);
    let mut out = Vec::new();
    let mut d = 2u64;
    while u128::from(d) * u128::from(d) <= u128::from(n) {
        if n.is_multiple_of(d) {
            let mut e = 0u32;
            while n.is_multiple_of(d) {
                n /= d;
                e += 1;
            }
            out.push((d, e));
        }
        d += 1;
    }
    if n > 1 {
        out.push((n, 1));
    }
    out
}

#[cfg(test)]
mod unit {
    use super::*;

    #[test]
    fn factorize_basics() {
        assert_eq!(factorize_u64(12), vec![(2, 2), (3, 1)]);
        assert_eq!(factorize_u64(97), vec![(97, 1)]);
        assert_eq!(factorize_u64(2), vec![(2, 1)]);
    }

    #[test]
    fn target_accumulates_multiset() {
        let inst = Instance::new(vec![4, 6], 1);
        let t = inst.target();
        assert_eq!(t.get(&2), Some(&3));
        assert_eq!(t.get(&3), Some(&1));
        assert_eq!(inst.interval_len(), 6);
    }
}
