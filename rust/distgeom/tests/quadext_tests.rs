//! Tests de la aritmética exacta en Q(√d).

use distgeom::quadext::QuadExt;
use std::cmp::Ordering;

fn q(n: i64, d: i64) -> QuadExt {
    QuadExt::from_ratio(n, d)
}

#[test]
fn rational_arithmetic() {
    let a = q(1, 2);
    let b = q(1, 3);
    assert_eq!(a.clone() + b.clone(), q(5, 6));
    assert_eq!(a.clone() - b.clone(), q(1, 6));
    assert_eq!(a * b, q(1, 6));
}

#[test]
fn quadratic_multiplication() {
    // (1 + √5)(1 - √5) = 1 - 5 = -4
    let x = QuadExt::new_quad(1, 1, 1, 1, 5);
    let y = QuadExt::new_quad(1, 1, -1, 1, 5);
    assert_eq!(x * y, q(-4, 1));
    // ((1+√5)/2)² = (3+√5)/2  (φ² = φ + 1)
    let phi = QuadExt::new_quad(1, 2, 1, 2, 5);
    assert_eq!(phi.clone() * phi, QuadExt::new_quad(3, 2, 1, 2, 5));
}

#[test]
fn sign_of_quadratic_numbers() {
    // 2 - √3 > 0 (porque 4 > 3), 1 - √3 < 0 (porque 1 < 3)
    let x = QuadExt::new_quad(2, 1, -1, 1, 3);
    assert_eq!(x.sign(), Ordering::Greater);
    let y = QuadExt::new_quad(1, 1, -1, 1, 3);
    assert_eq!(y.sign(), Ordering::Less);
    // -3 + 2√3 > 0 (12 > 9)
    let z = QuadExt::new_quad(-3, 1, 2, 1, 3);
    assert_eq!(z.sign(), Ordering::Greater);
    assert_eq!(q(0, 1).sign(), Ordering::Equal);
    assert_eq!(q(-7, 3).sign(), Ordering::Less);
}

#[test]
fn mixing_rational_with_quadratic_is_ok() {
    // b=0 actúa como comodín de d
    let one = q(1, 1);
    let s3 = QuadExt::new_quad(0, 1, 1, 1, 3);
    assert_eq!((one + s3.clone()) - s3.clone(), q(1, 1));
    assert_eq!(s3.clone() * s3, q(3, 1));
}

#[test]
#[should_panic]
fn mismatched_radicands_panic() {
    let s3 = QuadExt::new_quad(0, 1, 1, 1, 3);
    let s5 = QuadExt::new_quad(0, 1, 1, 1, 5);
    let _ = s3 + s5;
}
