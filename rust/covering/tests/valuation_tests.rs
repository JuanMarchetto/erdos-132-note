//! Tests de valuaciones p-ádicas: la versión por intervalo (sin factorizar)
//! debe coincidir con la valuación naive elemento a elemento.

use covering::valuation::{v_p_naive, valuations_in_interval};

/// Barrido exhaustivo en rangos chicos contra la valuación naive.
#[test]
fn interval_valuations_match_naive_small_ranges() {
    let primes = [2u64, 3, 5, 7, 11, 13];
    for &p in &primes {
        for start in 1u128..=500 {
            let len = 30u64;
            let vals = valuations_in_interval(start, len, p);
            assert_eq!(vals.len(), len as usize);
            for i in 0..len {
                let m = start + i as u128;
                assert_eq!(
                    vals[i as usize],
                    v_p_naive(m, p),
                    "v_{p}({m}) difiere (start={start}, i={i})"
                );
            }
        }
    }
}

/// Cerca de potencias exactas de p: los saltos de valuación alta.
#[test]
fn interval_valuations_at_prime_powers() {
    // 2^40 - 5 .. 2^40 + 25
    let start = (1u128 << 40) - 5;
    let vals = valuations_in_interval(start, 30, 2);
    for i in 0..30u64 {
        let m = start + i as u128;
        assert_eq!(vals[i as usize], v_p_naive(m, 2), "v_2({m})");
    }
    // 3^30 alrededor
    let p3_30 = 3u128.pow(30);
    let start = p3_30 - 10;
    let vals = valuations_in_interval(start, 21, 3);
    for i in 0..21u64 {
        let m = start + i as u128;
        assert_eq!(vals[i as usize], v_p_naive(m, 3), "v_3({m})");
    }
}

/// Offsets enormes (u128 lejos del rango u64): consistencia con naive sobre u128.
#[test]
fn interval_valuations_huge_offsets() {
    let start = (1u128 << 100) + 12345;
    for &p in &[2u64, 3, 5, 101] {
        let vals = valuations_in_interval(start, 50, p);
        for i in 0..50u64 {
            let m = start + i as u128;
            assert_eq!(vals[i as usize], v_p_naive(m, p), "v_{p}({m})");
        }
    }
}

/// Elementos sin el factor p tienen valuación 0; múltiplos de p^k la correcta.
#[test]
fn valuation_fixed_cases() {
    assert_eq!(v_p_naive(1, 2), 0);
    assert_eq!(v_p_naive(8, 2), 3);
    assert_eq!(v_p_naive(12, 2), 2);
    assert_eq!(v_p_naive(12, 3), 1);
    assert_eq!(v_p_naive(81, 3), 4);
    assert_eq!(v_p_naive(7, 5), 0);
    let vals = valuations_in_interval(8, 5, 2); // 8,9,10,11,12
    assert_eq!(vals, vec![3, 0, 1, 0, 2]);
}
