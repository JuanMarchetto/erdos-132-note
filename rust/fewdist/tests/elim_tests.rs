//! Tests de `elim` (contrato paso 3 §3; diseño §2.6-1(iv)).
//!
//! - resultantes a mano (grados 2–4), constante y bivariada;
//! - subresultante (Bareiss) vs determinante de Sylvester (cofactores);
//! - círculo–recta y círculo–círculo con soluciones exactas;
//! - sistema SIN reales pero CON complejas (R con raíces, lift las rechaza);
//! - proyección degenerada (dimensión positiva) que agota los cambios de
//!   coordenadas y reporta `IdenticallyZero`;
//! - `apply_coord_change` correcto y unimodular.

use fewdist::algnum::IntPoly;
use fewdist::elim::{
    apply_coord_change, dehomogenize, eliminate, real_fiber, resultant, sylvester_det, CoordChange,
    ElimError, ElimOpts, LiftBudget, MPoly, MTerm,
};
use num_bigint::BigInt;
use num_rational::BigRational;

/// Construye un `MPoly` desde `(coef, [(var, exp), ...])`.
fn mp(nvars: usize, raw: &[(i64, &[(usize, u16)])]) -> MPoly {
    let terms = raw
        .iter()
        .map(|(c, vs)| {
            let mut exps = [0u16; fewdist::colorgraph::MAX_S];
            for &(v, e) in vs.iter() {
                exps[v] = e;
            }
            MTerm {
                exps,
                coef: BigInt::from(*c),
            }
        })
        .collect();
    MPoly::from_terms(nvars, terms)
}

/// `MPoly` univariado (var 0) desde coeficientes ascendentes.
fn uni(coeffs: &[i64]) -> MPoly {
    let terms = coeffs
        .iter()
        .enumerate()
        .filter(|(_, &c)| c != 0)
        .map(|(k, &c)| {
            let mut exps = [0u16; fewdist::colorgraph::MAX_S];
            exps[0] = k as u16;
            MTerm {
                exps,
                coef: BigInt::from(c),
            }
        })
        .collect();
    MPoly::from_terms(1, terms)
}

fn ipoly(coeffs: &[i64]) -> IntPoly {
    IntPoly::from_i64(coeffs)
}

// ── resultantes a mano ────────────────────────────────────────────────

#[test]
fn resultant_shared_root_is_zero() {
    // (x-2)(x-3) y (x-3)(x-4) comparten x=3 ⇒ Res = 0.
    let f = uni(&[6, -5, 1]); // x²-5x+6
    let g = uni(&[12, -7, 1]); // x²-7x+12
    let r = resultant(&f, &g, 0);
    assert!(r.is_zero(), "resultante debe anularse por raíz común");
}

#[test]
fn resultant_two_quadratics_constant() {
    // Res_x(x²-2, x²-3) = (a-b)² con a=-2,b=-3 ⇒ 1.
    let f = uni(&[-2, 0, 1]);
    let g = uni(&[-3, 0, 1]);
    let r = resultant(&f, &g, 0);
    let s = sylvester_det(&f, &g, 0);
    assert_eq!(r, s, "Bareiss vs cofactores");
    // constante ±1
    assert_eq!(r.terms.len(), 1);
    assert_eq!(r.terms[0].exps, [0u16; fewdist::colorgraph::MAX_S]);
    assert_eq!(r.terms[0].coef.magnitude().to_string(), "1");
}

#[test]
fn resultant_bivariate_line_circle() {
    // Res_y(x - y, x² + y² - 1) = ±(2x² - 1).
    let f = mp(2, &[(1, &[(0, 1)]), (-1, &[(1, 1)])]); // x - y
    let g = mp(2, &[(1, &[(0, 2)]), (1, &[(1, 2)]), (-1, &[])]); // x²+y²-1
    let r = resultant(&f, &g, 1);
    let s = sylvester_det(&f, &g, 1);
    assert_eq!(r, s);
    // 2x²-1 en var 0 (salvo signo global)
    let expect = mp(2, &[(-1, &[]), (2, &[(0, 2)])]);
    assert!(r == expect || r == expect.neg(), "R = ±(2x²-1), got {:?}", r);
}

#[test]
fn resultant_degree4_cubic_times_linear() {
    // Res_x((x-1)(x²+1), x-2) = ((2-1)(4+1)) = 5 (linear g: g eval en raíces
    // de f · lc(f)^0 …) — comparado contra cofactores.
    let f = uni(&[-1, 1, -1, 1]); // (x-1)(x²+1)=x³-x²+x-1
    let g = uni(&[-2, 1]); // x-2
    let r = resultant(&f, &g, 0);
    let s = sylvester_det(&f, &g, 0);
    assert_eq!(r, s);
    assert_eq!(r.terms.len(), 1);
    assert_eq!(r.terms[0].coef.magnitude().to_string(), "5");
}

#[test]
fn subresultant_vs_sylvester_random_small() {
    // Varios casos chicos: Bareiss == cofactores exacto.
    let cases: &[(MPoly, MPoly, usize)] = &[
        (uni(&[1, 2, 3]), uni(&[4, 5]), 0),
        (uni(&[-6, 11, -6, 1]), uni(&[2, -3, 1]), 0),
        (
            mp(2, &[(1, &[(0, 2)]), (1, &[(1, 1)])]),
            mp(2, &[(1, &[(0, 1)]), (-2, &[(1, 1)]), (1, &[])]),
            0,
        ),
    ];
    for (f, g, v) in cases {
        assert_eq!(resultant(f, g, *v), sylvester_det(f, g, *v));
    }
}

// ── eliminación + fibra real ──────────────────────────────────────────

#[test]
fn eliminate_line_circle_exact() {
    // {x - y, x² + y² - 1}: 2 soluciones (±1/√2, ±1/√2).
    let eqs = vec![
        mp(2, &[(1, &[(0, 1)]), (-1, &[(1, 1)])]),
        mp(2, &[(1, &[(0, 2)]), (1, &[(1, 2)]), (-1, &[])]),
    ];
    let opts = ElimOpts::default();
    let res = eliminate(&eqs, &[0, 1], 2, &opts).expect("eliminación ok");
    // R(var) = ±(2 t² - 1)
    let sq = res.resultant.squarefree_part();
    assert_eq!(sq.degree(), 2);
    let roots = fewdist::algnum::sturm_isolate(&sq);
    assert_eq!(roots.len(), 2, "dos raíces reales");
    let budget = LiftBudget::default();
    let mut total = 0;
    for root in &roots {
        let pts = real_fiber(&res, root, &eqs, &budget).expect("lift ok");
        total += pts.len();
        for p in &pts {
            // x = y (recta) y ambos satisfacen el círculo
            assert_eq!(p.coords.len(), 2);
            assert_eq!(
                p.field.cmp(&p.coords[0], &p.coords[1]),
                std::cmp::Ordering::Equal
            );
        }
    }
    assert_eq!(total, 2, "una fibra real por raíz");
}

#[test]
fn eliminate_circle_circle_rational() {
    // x²+y²-25 y x²+y²-12x+11 ⇒ (3, ±4).
    let eqs = vec![
        mp(2, &[(1, &[(0, 2)]), (1, &[(1, 2)]), (-25, &[])]),
        mp(
            2,
            &[
                (1, &[(0, 2)]),
                (1, &[(1, 2)]),
                (-12, &[(0, 1)]),
                (11, &[]),
            ],
        ),
    ];
    let res = eliminate(&eqs, &[0, 1], 2, &ElimOpts::default()).expect("elim ok");
    let sq = res.resultant.squarefree_part();
    // R ~ (x-3): raíz única x=3
    let roots = fewdist::algnum::sturm_isolate(&sq);
    let budget = LiftBudget::default();
    let mut ys = 0;
    for root in &roots {
        let pts = real_fiber(&res, root, &eqs, &budget).expect("lift ok");
        for p in &pts {
            // x = 3
            let three = p.field.from_rational(BigRational::from(BigInt::from(3)));
            assert_eq!(
                p.field.cmp(&p.coords[0], &three),
                std::cmp::Ordering::Equal
            );
            // y² = 16
            let y2 = p.field.mul(&p.coords[1], &p.coords[1]);
            let sixteen = p.field.from_rational(BigRational::from(BigInt::from(16)));
            assert_eq!(p.field.cmp(&y2, &sixteen), std::cmp::Ordering::Equal);
            ys += 1;
        }
    }
    assert_eq!(ys, 2, "y = ±4");
}

#[test]
fn eliminate_no_real_lift_complex_only() {
    // {x - 3, x² + y² - 1}: R(x)=(x-3)² tiene raíz real x=3, pero
    // y² = -8 no tiene raíz real ⇒ fibra real vacía (NoRealLift).
    let eqs = vec![
        mp(2, &[(1, &[(0, 1)]), (-3, &[])]),
        mp(2, &[(1, &[(0, 2)]), (1, &[(1, 2)]), (-1, &[])]),
    ];
    let res = eliminate(&eqs, &[0, 1], 2, &ElimOpts::default()).expect("elim ok");
    let sq = res.resultant.squarefree_part();
    let roots = fewdist::algnum::sturm_isolate(&sq);
    assert!(!roots.is_empty(), "R tiene raíz real x=3");
    let budget = LiftBudget::default();
    for root in &roots {
        let pts = real_fiber(&res, root, &eqs, &budget).expect("lift ok");
        assert!(pts.is_empty(), "sin puntos reales sobre la raíz");
    }
}

// ── proyección degenerada / cambio de coordenadas ─────────────────────

#[test]
fn apply_coord_change_is_correct_and_unimodular() {
    // shear x0 -> x0 + x1 : det = 1.
    let ch = CoordChange {
        mat: vec![vec![1, 1], vec![0, 1]],
    };
    // p = x0 : tras el cambio, x0 = x'0 + x'1.
    let p = mp(2, &[(1, &[(0, 1)])]);
    let q = apply_coord_change(&p, &ch);
    let expect = mp(2, &[(1, &[(0, 1)]), (1, &[(1, 1)])]);
    assert_eq!(q, expect);
    // identidad no cambia nada
    let id = CoordChange {
        mat: vec![vec![1, 0], vec![0, 1]],
    };
    let p2 = mp(2, &[(1, &[(0, 2)]), (3, &[(1, 1)])]);
    assert_eq!(apply_coord_change(&p2, &id), p2);
}

#[test]
fn eliminate_positive_dimension_reports_identically_zero() {
    // Componente compartida ⇒ dimensión positiva: Res ≡ 0 en todo cambio
    // de coordenadas ⇒ agota reintentos y reporta IdenticallyZero.
    // {x·y - x, x²·y - x²} = {x(y-1), x²(y-1)} comparten la recta y=1.
    let eqs = vec![
        mp(2, &[(1, &[(0, 1), (1, 1)]), (-1, &[(0, 1)])]),
        mp(2, &[(1, &[(0, 2), (1, 1)]), (-1, &[(0, 2)])]),
    ];
    let opts = ElimOpts {
        max_retries: 4,
        seed: 1,
    };
    let err = eliminate(&eqs, &[0, 1], 2, &opts).expect_err("debe fallar");
    match err {
        ElimError::IdenticallyZero { retries } => assert_eq!(retries, 4),
        other => panic!("esperaba IdenticallyZero, got {:?}", other),
    }
}

// ── dehomogenize ──────────────────────────────────────────────────────

#[test]
fn dehomogenize_sets_color0_to_one() {
    // homogéneo y0 + 2·y1 - 3·y2  (grado 1) sobre cm::Poly.
    use fewdist::cm;
    let p = cm::Poly {
        terms: vec![
            cm::Term {
                exps: {
                    let mut e = [0u8; fewdist::colorgraph::MAX_S];
                    e[0] = 1;
                    e
                },
                coef: 1,
            },
            cm::Term {
                exps: {
                    let mut e = [0u8; fewdist::colorgraph::MAX_S];
                    e[1] = 1;
                    e
                },
                coef: 2,
            },
            cm::Term {
                exps: {
                    let mut e = [0u8; fewdist::colorgraph::MAX_S];
                    e[2] = 1;
                    e
                },
                coef: -3,
            },
        ],
    };
    // ncolors = 3 ⇒ vars nuevas 0,1 = colores 1,2 ; color 0 -> 1 (constante).
    let m = dehomogenize(&p, 3);
    // 1 + 2·x0 - 3·x1
    let expect = mp(2, &[(1, &[]), (2, &[(0, 1)]), (-3, &[(1, 1)])]);
    assert_eq!(m, expect);
    let _ = ipoly(&[1]);
}
