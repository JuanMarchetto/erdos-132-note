//! Valuaciones p-ádicas exactas sobre intervalos, SIN factorizar cada elemento.
//!
//! La técnica: para cada potencia `p^k`, los múltiplos de `p^k` dentro de
//! `[start, start+len)` se localizan con una sola división (`start mod p^k`)
//! y se recorren con paso `p^k`. Sumar 1 por nivel reconstruye la valuación:
//! `v_p(m) = #{k >= 1 : p^k | m}`.

/// Valuación p-ádica naive de un solo entero (referencia para tests).
///
/// # Panics
/// Si `p < 2` o `m == 0`.
pub fn v_p_naive(mut m: u128, p: u64) -> u32 {
    assert!(p >= 2, "p debe ser >= 2");
    assert!(m >= 1, "m debe ser >= 1");
    let p = u128::from(p);
    let mut v = 0u32;
    while m.is_multiple_of(p) {
        m /= p;
        v += 1;
    }
    v
}

/// Valuaciones `v_p(start + i)` para `i in 0..len`, sin factorizar:
/// solo divisiones por potencias de `p` a partir de `start mod p^k`.
///
/// # Panics
/// Si `p < 2`, `start == 0`, o `start + len` desborda `u128`.
pub fn valuations_in_interval(start: u128, len: u64, p: u64) -> Vec<u32> {
    assert!(p >= 2, "p debe ser >= 2");
    assert!(start >= 1, "start debe ser >= 1");
    let len_u = u128::from(len);
    assert!(
        start.checked_add(len_u).is_some(),
        "start + len desborda u128"
    );
    let mut vals = vec![0u32; len as usize];
    let p = u128::from(p);
    let mut pk = p; // potencia actual p^k
    loop {
        // primer índice i con p^k | (start + i)
        let rem = start % pk;
        let first = if rem == 0 { 0 } else { pk - rem };
        if first >= len_u {
            // sin múltiplos de p^k en el intervalo → tampoco de potencias mayores
            break;
        }
        let mut i = first;
        while i < len_u {
            vals[i as usize] += 1;
            i += pk;
        }
        match pk.checked_mul(p) {
            Some(next) => pk = next,
            // p^{k+1} > u128::MAX >= todo elemento del intervalo
            None => break,
        }
    }
    vals
}

#[cfg(test)]
mod unit {
    use super::*;

    #[test]
    fn empty_interval() {
        assert!(valuations_in_interval(10, 0, 2).is_empty());
    }
}
