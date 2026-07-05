//! Tests de `leafcert::solve` (contrato paso 3 §4.1 punto 4; diseño
//! `phase-c-design.md` §2.6 item 1(i)-(ii)).
//!
//! Sobre hojas conocidas de `known.rs` (R7, R6⁺): el solver arranca
//! Newton (exacto, `BigRational`) desde la caja de `bnb::cm_feasible` y
//! adivina el minpoly de cada coordenada con `algnum::guess_minpoly`.
//! Los minpolys esperados se derivaron independientemente (sympy,
//! `minimal_polynomial` sobre las raíces exactas de
//! `t³ − 7t² + 14t − 7` para R7; racionales exactos para R6⁺) — no son
//! un artefacto circular del propio solver.

use fewdist::algnum::IntPoly;
use fewdist::known::e7_configs;
use fewdist::leafcert::{solve_leaf, SolveOpts};

/// R6⁺ (hexágono + centro): distancias² exactas 4 (diámetro, color 0),
/// 3 (color 1), 1 (color 2). Deshomogeneizado por el diámetro:
/// y₁ = 3/4, y₂ = 1/4 — minpolys racionales de grado 1.
#[test]
fn solver_r6plus_da_minpolys_racionales_correctos() {
    let configs = e7_configs();
    let r6plus = configs.iter().find(|c| c.id == "R6plus").expect("R6plus presente");
    let opts = SolveOpts::default();
    let candidates = solve_leaf(&r6plus.coloring, &opts);
    assert!(!candidates.is_empty(), "R6plus: el solver no produjo candidatos");

    let expected_y1 = IntPoly::from_i64(&[-3, 4]); // 4t - 3 = 0 ⟺ t = 3/4
    let expected_y2 = IntPoly::from_i64(&[-1, 4]); // 4t - 1 = 0 ⟺ t = 1/4

    let hit = candidates.iter().any(|cand| {
        cand.coords.len() == 3
            && cand.coords[0].minpoly.as_ref() == Some(&IntPoly::from_i64(&[-1, 1]))
            && cand.coords[1].minpoly.as_ref() == Some(&expected_y1)
            && cand.coords[2].minpoly.as_ref() == Some(&expected_y2)
    });
    assert!(
        hit,
        "ningún candidato tiene los minpolys racionales esperados (3/4, 1/4): {:?}",
        candidates
    );
}

/// R7 (heptágono regular): las tres cuerdas² son raíces de
/// `t³ − 7t² + 14t − 7`. Deshomogeneizado por el diámetro (paso 3),
/// y₁ = cuerda₂²/cuerda₃² y y₂ = cuerda₁²/cuerda₃² son algebraicos de
/// grado 3 EXACTOS: `t³−6t²+5t−1` y `t³−5t²+6t−1` respectivamente
/// (derivados con sympy fuera de este repo, independientes del solver).
#[test]
fn solver_r7_da_minpolys_cubicos_correctos() {
    let configs = e7_configs();
    let r7 = configs.iter().find(|c| c.id == "R7").expect("R7 presente");
    let opts = SolveOpts::default();
    let candidates = solve_leaf(&r7.coloring, &opts);
    assert!(!candidates.is_empty(), "R7: el solver no produjo candidatos");

    let expected_y1 = IntPoly::from_i64(&[-1, 5, -6, 1]); // t^3 - 6t^2 + 5t - 1
    let expected_y2 = IntPoly::from_i64(&[-1, 6, -5, 1]); // t^3 - 5t^2 + 6t - 1

    let hit = candidates.iter().any(|cand| {
        cand.coords.len() == 3
            && cand.coords[1].minpoly.as_ref() == Some(&expected_y1)
            && cand.coords[2].minpoly.as_ref() == Some(&expected_y2)
    });
    assert!(
        hit,
        "ningún candidato tiene los minpolys cúbicos esperados de R7: {:?}",
        candidates
    );
}

/// La coordenada 0 (deshomogeneización `y₁ = 1`) es siempre exactamente
/// 1 en todo candidato producido (invariante estructural, no depende de
/// la hoja).
#[test]
fn coord0_es_siempre_uno() {
    let configs = e7_configs();
    let opts = SolveOpts::default();
    for cfg in &configs {
        let candidates = solve_leaf(&cfg.coloring, &opts);
        for cand in &candidates {
            assert_eq!(
                cand.coords[0].minpoly.as_ref(),
                Some(&IntPoly::from_i64(&[-1, 1])),
                "coloring {}: coords[0] no es 1",
                cfg.id
            );
        }
    }
}
