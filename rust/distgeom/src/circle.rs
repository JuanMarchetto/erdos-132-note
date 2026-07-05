//! Enumerador (stub) de intersecciones círculo-círculo.
//!
//! Entrada: dos circunferencias con centros y radios² RACIONALES.
//! Salida: las soluciones exactas en la extensión cuadrática `Q(√Δ)`,
//! o un certificado exacto de que no hay intersección (Δ < 0).
//!
//! Derivación (origen trasladado a `c1`, `e = c2 - c1`):
//! la recta radical es `P·e = k` con `k = (r1² - r2² + |e|²)/2`;
//! parametrizando `P = (k/|e|²)e + t·e⊥` y sustituyendo en `|P|² = r1²`,
//! queda `t² = Δ` con `Δ = (r1² - k²/|e|²)/|e|²` racional. Los puntos son
//! `c1 + (k/|e|²)e ± √Δ·e⊥`, con coordenadas en `Q(√(num(Δ)·den(Δ)))`.
//!
//! Este es el paso base del "descenso por arista-diámetro" del plan #132:
//! decidir por álgebra exacta si un config conocido se extiende.

use crate::quadext::QuadExt;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};

/// Circunferencia con centro y radio² racionales.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Circle {
    pub center: (BigRational, BigRational),
    pub r_sq: BigRational,
}

/// Punto con coordenadas en `Q(√D)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuadPoint {
    pub x: QuadExt,
    pub y: QuadExt,
}

/// Resultado exacto de la intersección.
// Variantes de tamaño dispar: es un tipo de resultado efímero, no se
// almacena en colecciones grandes; boxearlo solo ensuciaría el matching.
#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Intersection {
    /// Misma circunferencia: infinitos puntos.
    SameCircle,
    /// Concéntricas de radios distintos: vacío (sin discriminante).
    ConcentricDistinct,
    /// Sin intersección; `discriminant < 0` es el certificado exacto.
    Empty { discriminant: BigRational },
    /// Tangencia: un único punto, racional.
    Tangent((BigRational, BigRational)),
    /// Dos puntos, conjugados en `Q(√D)`.
    TwoPoints(QuadPoint, QuadPoint),
}

/// Intersección exacta de dos circunferencias.
///
/// # Panics
/// Si algún radio² no es positivo.
pub fn circle_circle_intersection(c1: &Circle, c2: &Circle) -> Intersection {
    assert!(c1.r_sq.is_positive(), "r1² debe ser > 0");
    assert!(c2.r_sq.is_positive(), "r2² debe ser > 0");

    let ex = &c2.center.0 - &c1.center.0;
    let ey = &c2.center.1 - &c1.center.1;
    let e_sq = &ex * &ex + &ey * &ey;

    if e_sq.is_zero() {
        return if c1.r_sq == c2.r_sq {
            Intersection::SameCircle
        } else {
            Intersection::ConcentricDistinct
        };
    }

    let two = BigRational::from(BigInt::from(2));
    let k = (&c1.r_sq - &c2.r_sq + &e_sq) / &two;
    // punto base sobre la recta radical (relativo a c1)
    let s = &k / &e_sq;
    let px = &c1.center.0 + &s * &ex;
    let py = &c1.center.1 + &s * &ey;
    // t² = Δ
    let disc = (&c1.r_sq - &k * &k / &e_sq) / &e_sq;

    if disc.is_negative() {
        return Intersection::Empty { discriminant: disc };
    }
    if disc.is_zero() {
        return Intersection::Tangent((px, py));
    }

    // √Δ = √(num·den) / den, con den > 0 (BigRational está reducido).
    let num = disc.numer().clone();
    let den = disc.denom().clone();
    let d = &num * &den; // radicando entero > 0
    let inv_den = BigRational::new(BigInt::from(1), den);

    // P = (px, py) ± √Δ · (-ey, ex)
    let bx = -&ey * &inv_den;
    let by = ex * inv_den;
    let p_plus = QuadPoint {
        x: QuadExt::new(px.clone(), bx.clone(), d.clone()),
        y: QuadExt::new(py.clone(), by.clone(), d.clone()),
    };
    let p_minus = QuadPoint {
        x: QuadExt::new(px, -bx, d.clone()),
        y: QuadExt::new(py, -by, d),
    };
    Intersection::TwoPoints(p_plus, p_minus)
}
