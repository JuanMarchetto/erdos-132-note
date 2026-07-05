//! Tests de la aritmética diádica exacta (referencia del filtro E3),
//! con oráculo independiente en `BigRational`.

use fewdist::dyadic::{DyInterval, Dyadic};
use num_bigint::BigInt;
use num_rational::BigRational;

/// Oráculo: valor exacto del diádico como racional.
fn to_rat(d: &Dyadic) -> BigRational {
    let two = BigRational::from(BigInt::from(2));
    let mut r = BigRational::from(d.mantissa().clone());
    let e = d.exp();
    for _ in 0..e.abs() {
        if e >= 0 {
            r *= &two;
        } else {
            r /= &two;
        }
    }
    r
}

/// PRNG determinista chiquito (xorshift), sin deps.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn dyadic(&mut self) -> Dyadic {
        let m = (self.next() % 2048) as i64 - 1024;
        let e = (self.next() % 16) as i64 - 8;
        Dyadic::new(BigInt::from(m), e)
    }
}

#[test]
fn arithmetic_matches_rational_oracle() {
    let mut rng = Rng(0xC0FFEE);
    for _ in 0..500 {
        let a = rng.dyadic();
        let b = rng.dyadic();
        assert_eq!(to_rat(&a.add(&b)), to_rat(&a) + to_rat(&b));
        assert_eq!(to_rat(&a.sub(&b)), to_rat(&a) - to_rat(&b));
        assert_eq!(to_rat(&a.mul(&b)), to_rat(&a) * to_rat(&b));
        assert_eq!(to_rat(&a.neg()), -to_rat(&a));
        assert_eq!(a.cmp(&b), to_rat(&a).cmp(&to_rat(&b)));
    }
}

#[test]
fn normalization_and_basics() {
    // 4·2^-1 = 2 = 1·2^1
    let a = Dyadic::new(BigInt::from(4), -1);
    assert_eq!(a, Dyadic::from_int(2));
    assert_eq!(a.mantissa(), &BigInt::from(1));
    assert_eq!(a.exp(), 1);
    assert!(Dyadic::zero().is_zero());
    assert_eq!(Dyadic::zero().sign(), 0);
    assert_eq!(Dyadic::from_int(-3).sign(), -1);
    assert_eq!(Dyadic::from_ratio_pow2(3, 2), Dyadic::new(BigInt::from(3), -2));
    // cero con exponente raro normaliza a e = 0
    assert_eq!(Dyadic::new(BigInt::from(0), 55), Dyadic::zero());
}

#[test]
fn round_out_is_outward_and_exact_when_fits() {
    let mut rng = Rng(0xBADA55);
    for _ in 0..300 {
        let a = rng.dyadic();
        for prec in [1u64, 3, 8, 60] {
            let dn = a.round_down(prec);
            let up = a.round_up(prec);
            assert!(to_rat(&dn) <= to_rat(&a), "round_down subió");
            assert!(to_rat(&up) >= to_rat(&a), "round_up bajó");
            assert!(dn.mantissa_bits() <= prec);
            assert!(up.mantissa_bits() <= prec + 1); // carry puede sumar 1 bit
            if a.mantissa_bits() <= prec {
                assert_eq!(dn, a);
                assert_eq!(up, a);
            }
        }
    }
}

#[test]
fn interval_ops_contain_all_products() {
    let mut rng = Rng(0x132132);
    for _ in 0..300 {
        let (a1, a2) = (rng.dyadic(), rng.dyadic());
        let (b1, b2) = (rng.dyadic(), rng.dyadic());
        let ia = if a1 <= a2 {
            DyInterval::new(a1.clone(), a2.clone())
        } else {
            DyInterval::new(a2.clone(), a1.clone())
        };
        let ib = if b1 <= b2 {
            DyInterval::new(b1.clone(), b2.clone())
        } else {
            DyInterval::new(b2.clone(), b1.clone())
        };
        let prod = ia.mul(&ib);
        // todos los productos de endpoints caen dentro
        for x in [&a1, &a2] {
            for y in [&b1, &b2] {
                let p = x.mul(y);
                assert!(*prod.lo() <= p && p <= *prod.hi());
            }
        }
        let sum = ia.add(&ib);
        assert_eq!(*sum.lo(), a1.clone().min(a2.clone()).add(&b1.clone().min(b2.clone())));
    }
}

#[test]
fn interval_predicates_and_pow() {
    let i01 = DyInterval::new(Dyadic::zero(), Dyadic::one());
    assert!(i01.contains_zero());
    assert!(!i01.is_strictly_pos());
    let p = DyInterval::new(Dyadic::from_ratio_pow2(1, 2), Dyadic::from_ratio_pow2(3, 2));
    assert!(p.is_strictly_pos());
    let c = p.pow_nonneg(3);
    assert_eq!(*c.lo(), Dyadic::from_ratio_pow2(1, 6));
    assert_eq!(*c.hi(), Dyadic::from_ratio_pow2(27, 6));
    let n = DyInterval::new(Dyadic::from_int(-2), Dyadic::from_int(-1));
    assert!(n.is_strictly_neg());
    // mul_int con negativo invierte
    let m = p.mul_int(-4);
    assert_eq!(*m.lo(), Dyadic::from_int(-3));
    assert_eq!(*m.hi(), Dyadic::from_int(-1));
    // round_out solo ensancha
    let w = DyInterval::new(Dyadic::new(BigInt::from(1023), -10), Dyadic::new(BigInt::from(1025), -10));
    let r = w.round_out(4);
    assert!(*r.lo() <= *w.lo() && *w.hi() <= *r.hi());
}
