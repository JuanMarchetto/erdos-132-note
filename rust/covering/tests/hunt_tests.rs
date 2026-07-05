//! Tests del módulo `hunt`: generadores de familias adversariales n=4
//! (molde ES59), offsets adversariales por anclas CRT, y solver acotado.
//!
//! Regresiones duras: los récords verificados de definition.md
//! ({77,91,143}, x=5934 → f=4; {13,77,91,143}, x=5934 → f=5).

use covering::hunt::{
    adversarial_starts, assess, dyadic_prime_tuples, family_bad_triple_plus_one,
    family_semiprime_quartets, primes_in, Verdict,
};
use covering::instance::Instance;
use covering::solver::{brute_force_min_cover, min_cover_bounded};
use std::collections::HashSet;

#[test]
fn primes_in_basic() {
    assert_eq!(primes_in(7, 23), vec![7, 11, 13, 17, 19, 23]);
    assert_eq!(primes_in(14, 16), Vec::<u64>::new());
    assert_eq!(primes_in(2, 11), vec![2, 3, 5, 7, 11]);
}

/// El menor triple dyádico u < v < w < 2u es (7,11,13) — exactamente el de ES59.
#[test]
fn dyadic_triples_smallest_is_7_11_13() {
    let t = dyadic_prime_tuples(3, 2, 7);
    assert_eq!(t, vec![vec![7, 11, 13]]);
    // u=11: primos en (11,22) = {13,17,19} → 3 triples
    let t11 = dyadic_prime_tuples(3, 11, 11);
    assert_eq!(
        t11,
        vec![vec![11, 13, 17], vec![11, 13, 19], vec![11, 17, 19]]
    );
}

#[test]
fn dyadic_quadruple_11() {
    assert_eq!(dyadic_prime_tuples(4, 11, 11), vec![vec![11, 13, 17, 19]]);
    // no hay cuádruple dyádico con u < 11
    assert!(dyadic_prime_tuples(4, 2, 7).is_empty());
}

/// Pool de semiprimos sobre (7,11,13): {49,77,91,121,143,169}, C(6,4)=15 cuartetos.
#[test]
fn semiprime_pool_quartets_7_11_13() {
    let qs = family_semiprime_quartets(&[7, 11, 13]);
    assert_eq!(qs.len(), 15);
    let pool: HashSet<u64> = [49, 77, 91, 121, 143, 169].into_iter().collect();
    for q in &qs {
        assert_eq!(q.a.len(), 4);
        assert!(q.a.windows(2).all(|w| w[0] < w[1]), "ordenado y distinto");
        assert!(q.a.iter().all(|e| pool.contains(e)));
    }
    // triple malo ES59 + w²
    assert!(qs.iter().any(|q| q.a == vec![77, 91, 143, 169]));
    // cuarteto con dos cuadrados
    assert!(qs.iter().any(|q| q.a == vec![49, 77, 121, 169]));
}

/// Familia Thm-IV-plus: triple malo {77,91,143} + cuarto elemento d.
#[test]
fn bad_triple_plus_one_contains_thm4() {
    let f = family_bad_triple_plus_one(7, 11, 13);
    // el A de ES59 Thm IV (d = 13, múltiplo de w)
    assert!(f.iter().any(|c| c.a == vec![13, 77, 91, 143]));
    // d = u² = 49
    assert!(f.iter().any(|c| c.a == vec![49, 77, 91, 143]));
    for c in &f {
        assert_eq!(c.a.len(), 4);
        assert!(c.a.windows(2).all(|w| w[0] < w[1]), "distintos");
        for &b in [77u64, 91, 143].iter() {
            assert!(c.a.contains(&b), "contiene el triple malo");
        }
        let d =
            *c.a.iter()
                .find(|&&e| e != 77 && e != 91 && e != 143)
                .unwrap();
        assert!((2..=143).contains(&d), "d en rango [2, vw]");
    }
}

/// Los offsets adversariales para el triple ES59 incluyen el start récord 5935
/// (ancla c = 6·7·11·13 = 6006, ventana [5935, 6077]).
#[test]
fn adversarial_starts_hit_es59_record() {
    let s = adversarial_starts(&[77, 91, 143], 8, 100_000);
    assert!(s.contains(&5935), "debe contener el start récord de ES59");
    assert!(s.iter().all(|&x| x >= 1));
    let set: HashSet<u128> = s.iter().copied().collect();
    assert_eq!(set.len(), s.len(), "sin duplicados");

    let s4 = adversarial_starts(&[13, 77, 91, 143], 8, 100_000);
    assert!(s4.contains(&5935), "también para el A de Thm IV");
}

/// assess reproduce los récords conocidos con el chequeo covers() independiente.
#[test]
fn assess_reproduces_known_records() {
    match assess(&[77, 91, 143], 5935, 5) {
        Verdict::Exact { f, witness } => {
            assert_eq!(f, 4);
            assert!(Instance::new(vec![77, 91, 143], 5935).covers(&witness));
        }
        Verdict::ExceedsBound => panic!("f({{77,91,143}}, 5935) = 4, no > 5"),
    }
    match assess(&[13, 77, 91, 143], 5935, 5) {
        Verdict::Exact { f, witness } => {
            assert_eq!(f, 5);
            assert!(Instance::new(vec![13, 77, 91, 143], 5935).covers(&witness));
        }
        Verdict::ExceedsBound => panic!("f({{13,77,91,143}}, 5935) = 5, no > 5"),
    }
    // cota que se queda corta → ExceedsBound
    match assess(&[77, 91, 143], 5935, 3) {
        Verdict::ExceedsBound => {}
        Verdict::Exact { f, .. } => panic!("bounded(3) no debería hallar f={f}"),
    }
    match assess(&[2, 3], 5, 5) {
        Verdict::Exact { f, .. } => assert_eq!(f, 1),
        Verdict::ExceedsBound => panic!(),
    }
}

/// min_cover_bounded contra fuerza bruta, para todas las cotas 0..=4.
#[test]
fn bounded_matches_brute_force() {
    let a_sets: Vec<Vec<u64>> = vec![
        vec![2, 3],
        vec![4, 6],
        vec![6, 10],
        vec![2, 2], // multiconjunto con offsets infactibles
        vec![9, 8, 5],
        vec![2, 3, 5],
    ];
    for a in &a_sets {
        for start in 1u128..=30 {
            let inst = Instance::new(a.clone(), start);
            let bf = brute_force_min_cover(&inst);
            for bound in 0usize..=4 {
                let bd = min_cover_bounded(&inst, bound).map(|c| c.elements.len());
                let expected = bf.filter(|&b| b <= bound);
                assert_eq!(
                    bd, expected,
                    "A={a:?} start={start} bound={bound}: bounded={bd:?} bf={bf:?}"
                );
            }
        }
    }
}

/// Búsqueda completa sobre los offsets generados para el triple ES59:
/// el máximo alcanzado es exactamente 4 (reproduce g(3)≥4 como BÚSQUEDA,
/// y g(3)=4 garantiza que nunca ve 5).
#[test]
fn hunt_es59_triple_finds_f4_over_generated_starts() {
    let starts = adversarial_starts(&[77, 91, 143], 8, 3000);
    let mut maxf = 0usize;
    for st in starts {
        match assess(&[77, 91, 143], st, 5) {
            Verdict::Exact { f, .. } => maxf = maxf.max(f),
            Verdict::ExceedsBound => panic!("f>5 imposible para n=3 (g(3)=4)"),
        }
    }
    assert_eq!(maxf, 4);
}
