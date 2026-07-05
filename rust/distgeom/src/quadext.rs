//! Aritmética exacta en extensiones cuadráticas simples `Q(√d)`.
//!
//! Un [`QuadExt`] es `a + b·√d` con `a, b` racionales exactos (`BigRational`)
//! y `d` entero `>= 0`. Invariantes de normalización:
//! - si `b == 0`, entonces `d == 0` (el radicando es un comodín: los números
//!   racionales operan con cualquier `Q(√d)`);
//! - si `d` es un cuadrado perfecto, se pliega a racional (`b = 0`).
//!
//! Operar dos números con radicandos distintos (ambos no racionales) es un
//! error de programa → panic. Para igualdad estructural confiable se
//! recomienda construir con `d` libre de cuadrados.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use std::cmp::Ordering;
use std::ops::{Add, Mul, Neg, Sub};

/// `a + b·√d`, exacto.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuadExt {
    a: BigRational,
    b: BigRational,
    d: BigInt,
}

impl QuadExt {
    /// Construye `a + b·√d` y normaliza.
    pub fn new(a: BigRational, b: BigRational, d: BigInt) -> Self {
        assert!(d >= BigInt::zero(), "radicando negativo no soportado");
        let mut x = QuadExt { a, b, d };
        x.normalize();
        x
    }

    /// Racional `n/den`.
    pub fn from_ratio(n: i64, den: i64) -> Self {
        Self::new(
            BigRational::new(BigInt::from(n), BigInt::from(den)),
            BigRational::zero(),
            BigInt::zero(),
        )
    }

    /// `(an/ad) + (bn/bd)·√d` con enteros chicos.
    pub fn new_quad(an: i64, ad: i64, bn: i64, bd: i64, d: i64) -> Self {
        Self::new(
            BigRational::new(BigInt::from(an), BigInt::from(ad)),
            BigRational::new(BigInt::from(bn), BigInt::from(bd)),
            BigInt::from(d),
        )
    }

    /// Racional exacto visto dentro de `Q(√d)` (con `b = 0`).
    pub fn from_rational_with_d(a: BigRational, _d: BigInt) -> Self {
        // b = 0 → d se normaliza a 0 (comodín); el parámetro documenta la intención.
        Self::new(a, BigRational::zero(), BigInt::zero())
    }

    /// Parte racional `a`.
    pub fn rational_part(&self) -> BigRational {
        self.a.clone()
    }

    /// Coeficiente del radical, `b`.
    pub fn radical_part(&self) -> BigRational {
        self.b.clone()
    }

    /// Radicando `d` (0 si el número es racional).
    pub fn radicand(&self) -> &BigInt {
        &self.d
    }

    pub fn is_zero(&self) -> bool {
        self.a.is_zero() && self.b.is_zero()
    }

    /// Signo exacto de `a + b·√d` como número real (con `√d >= 0`).
    pub fn sign(&self) -> Ordering {
        if self.b.is_zero() {
            return sign_rational(&self.a);
        }
        if self.a.is_zero() {
            return sign_rational(&self.b);
        }
        match (self.a.is_positive(), self.b.is_positive()) {
            (true, true) => Ordering::Greater,
            (false, false) => Ordering::Less,
            // signos mixtos: comparar a² con b²·d
            (a_pos, _) => {
                let a2 = &self.a * &self.a;
                let b2d = &self.b * &self.b * BigRational::from(self.d.clone());
                let cmp = a2.cmp(&b2d);
                if a_pos {
                    // a > 0, b < 0: positivo sii a² > b²d
                    cmp
                } else {
                    // a < 0, b > 0: positivo sii b²d > a²
                    cmp.reverse()
                }
            }
        }
    }

    fn normalize(&mut self) {
        if self.b.is_zero() {
            self.d = BigInt::zero();
            return;
        }
        if self.d.is_zero() {
            // b·√0 = 0
            self.b = BigRational::zero();
            return;
        }
        let root = self.d.sqrt();
        if &root * &root == self.d {
            // √d racional: plegar
            self.a = &self.a + &self.b * BigRational::from(root);
            self.b = BigRational::zero();
            self.d = BigInt::zero();
        }
    }

    /// Unifica radicandos (el racional es comodín). Panic si son incompatibles.
    fn unified_d(&self, other: &Self) -> BigInt {
        match (self.b.is_zero(), other.b.is_zero()) {
            (true, _) => other.d.clone(),
            (false, true) => self.d.clone(),
            (false, false) => {
                assert_eq!(
                    self.d, other.d,
                    "radicandos incompatibles: √{} vs √{}",
                    self.d, other.d
                );
                self.d.clone()
            }
        }
    }
}

fn sign_rational(r: &BigRational) -> Ordering {
    if r.is_zero() {
        Ordering::Equal
    } else if r.is_positive() {
        Ordering::Greater
    } else {
        Ordering::Less
    }
}

impl Add for QuadExt {
    type Output = QuadExt;
    fn add(self, rhs: QuadExt) -> QuadExt {
        let d = self.unified_d(&rhs);
        QuadExt::new(self.a + rhs.a, self.b + rhs.b, d)
    }
}

impl Sub for QuadExt {
    type Output = QuadExt;
    fn sub(self, rhs: QuadExt) -> QuadExt {
        let d = self.unified_d(&rhs);
        QuadExt::new(self.a - rhs.a, self.b - rhs.b, d)
    }
}

impl Mul for QuadExt {
    type Output = QuadExt;
    fn mul(self, rhs: QuadExt) -> QuadExt {
        let d = self.unified_d(&rhs);
        let dq = BigRational::from(d.clone());
        let a = &self.a * &rhs.a + &self.b * &rhs.b * dq;
        let b = &self.a * &rhs.b + &self.b * &rhs.a;
        QuadExt::new(a, b, d)
    }
}

impl Neg for QuadExt {
    type Output = QuadExt;
    fn neg(self) -> QuadExt {
        QuadExt::new(-self.a, -self.b, self.d)
    }
}
