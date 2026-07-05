//! Tests del enumerador (stub) de intersecciones círculo-círculo:
//! centros y radios² racionales → soluciones en extensión cuadrática Q(√Δ),
//! o certificado exacto de que no hay intersección.

use distgeom::circle::{circle_circle_intersection, Circle, Intersection};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;

fn r(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn circle(x: i64, y: i64, r2n: i64, r2d: i64) -> Circle {
    Circle {
        center: (r(x, 1), r(y, 1)),
        r_sq: r(r2n, r2d),
    }
}

/// Círculos unitarios centrados en (0,0) y (2,0): tangentes en (1,0).
#[test]
fn tangent_circles() {
    let res = circle_circle_intersection(&circle(0, 0, 1, 1), &circle(2, 0, 1, 1));
    match res {
        Intersection::Tangent(p) => {
            assert_eq!(p, (r(1, 1), r(0, 1)));
        }
        other => panic!("esperaba tangencia, obtuve {other:?}"),
    }
}

/// Círculos unitarios centrados en (0,0) y (1,0): dos puntos
/// (1/2, ±√3/2). Verificación: x = 1/2 exacto, y² = 3/4 exacto.
#[test]
fn two_intersection_points() {
    let res = circle_circle_intersection(&circle(0, 0, 1, 1), &circle(1, 0, 1, 1));
    match res {
        Intersection::TwoPoints(p1, p2) => {
            for p in [&p1, &p2] {
                assert_eq!(p.x.rational_part(), r(1, 2));
                assert!(p.x.radical_part().is_zero(), "x es racional");
                assert!(p.y.rational_part().is_zero());
                // y² = 3/4
                let y2 = p.y.clone() * p.y.clone();
                assert_eq!(y2.rational_part(), r(3, 4));
                assert!(y2.radical_part().is_zero());
            }
            // los dos puntos son conjugados en y
            assert_eq!(p1.y.radical_part(), -p2.y.radical_part());
            assert_ne!(p1.y.radical_part(), p2.y.radical_part());
        }
        other => panic!("esperaba dos puntos, obtuve {other:?}"),
    }
}

/// Círculos lejanos: sin intersección, con certificado Δ < 0.
#[test]
fn disjoint_circles_certified() {
    let res = circle_circle_intersection(&circle(0, 0, 1, 1), &circle(10, 0, 1, 1));
    match res {
        Intersection::Empty { discriminant } => {
            assert!(discriminant < BigRational::zero(), "certificado Δ < 0");
        }
        other => panic!("esperaba vacío, obtuve {other:?}"),
    }
}

/// Un círculo contenido en el otro: también vacío con Δ < 0.
#[test]
fn nested_circles_certified() {
    let res = circle_circle_intersection(&circle(0, 0, 100, 1), &circle(0, 1, 1, 4));
    match res {
        Intersection::Empty { discriminant } => {
            assert!(discriminant < BigRational::zero());
        }
        other => panic!("esperaba vacío, obtuve {other:?}"),
    }
}

/// Círculos concéntricos: iguales → infinitos; distintos → vacío sin radical.
#[test]
fn concentric_circles() {
    let res = circle_circle_intersection(&circle(3, 4, 7, 2), &circle(3, 4, 7, 2));
    assert!(matches!(res, Intersection::SameCircle));
    let res = circle_circle_intersection(&circle(3, 4, 7, 2), &circle(3, 4, 9, 2));
    assert!(matches!(res, Intersection::ConcentricDistinct));
}

/// Caso con radical no trivial en x e y: círculos (0,0) r²=4 y (1,1) r²=1.
/// Los puntos de intersección deben satisfacer ambas ecuaciones exactamente.
#[test]
fn intersection_points_satisfy_both_equations() {
    let c1 = circle(0, 0, 4, 1);
    let c2 = circle(1, 1, 1, 1);
    let res = circle_circle_intersection(&c1, &c2);
    match res {
        Intersection::TwoPoints(p1, p2) => {
            for p in [&p1, &p2] {
                for c in [&c1, &c2] {
                    let dx = p.x.clone()
                        - distgeom::quadext::QuadExt::from_rational_with_d(
                            c.center.0.clone(),
                            p.x.radicand().clone(),
                        );
                    let dy = p.y.clone()
                        - distgeom::quadext::QuadExt::from_rational_with_d(
                            c.center.1.clone(),
                            p.y.radicand().clone(),
                        );
                    let lhs = dx.clone() * dx + dy.clone() * dy;
                    assert_eq!(lhs.rational_part(), c.r_sq);
                    assert!(lhs.radical_part().is_zero());
                }
            }
        }
        other => panic!("esperaba dos puntos, obtuve {other:?}"),
    }
}
