//! Tests del B&B de factibilidad real (filtro E3, `bnb`).
//!
//! La propiedad que NO se puede romper (regla del combo): el descarte
//! es sound — ninguna configuración realizable puede recibir
//! `Infeasible`. Se testea inyectando TODAS las configs conocidas
//! (E₇(3), E₈(4), E₉(4)) y todos los prefijos de sus formas canónicas.

use fewdist::bnb::{cm_feasible, verify_certificate, BnbParams, CertNode, Certificate, Verdict};
use fewdist::canon::canonical_form;
use fewdist::cm::cm_system;
use fewdist::colorgraph::{num_edges, Coloring};
use fewdist::known::{e7_configs, e8_configs, e9_configs};

fn params() -> BnbParams {
    BnbParams {
        max_nodes: 20_000,
        max_coord_depth: 30,
    }
}

/// Prefijo de `g` con los primeros `k` vértices (coloring inducido).
fn prefix(g: &Coloring, k: usize) -> Coloring {
    Coloring::from_vec(k, g.vec()[..num_edges(k)].to_vec())
}

#[test]
fn soundness_known_configs_and_prefixes_never_infeasible() {
    for cfg in e7_configs()
        .iter()
        .chain(e8_configs().iter())
        .chain(e9_configs().iter())
    {
        let canon = canonical_form(&cfg.coloring);
        for k in 3..=canon.n() {
            let sub = prefix(&canon, k);
            let sys = cm_system(&sub);
            let verdict = cm_feasible(&sys, &params());
            assert!(
                !verdict.is_infeasible(),
                "E3 mató {} (prefijo k={k}): filtro UNSOUND",
                cfg.id
            );
        }
    }
}

#[test]
fn monochromatic_k4_is_infeasible_with_verified_certificate() {
    // K4 monocromo = tetraedro regular: CM₄ = 4y³ ≠ 0 en el simplex
    let g = Coloring::from_vec(4, vec![0; 6]);
    let sys = cm_system(&g);
    match cm_feasible(&sys, &params()) {
        Verdict::Infeasible(cert) => {
            assert!(verify_certificate(&sys, &cert), "certificado no verifica");
        }
        Verdict::Unknown(_) => panic!("K4 monocromo debería ser infactible"),
    }
}

#[test]
fn unit_square_coloring_is_retained() {
    // cuadrado: 4 lados color 1, 2 diagonales color 0 — realizable
    // (y = (2/3, 1/3) tras normalizar al simplex)
    // puntos (0,0),(1,0),(1,1),(0,1): pares (1,0),(2,0),(2,1),(3,0),(3,1),(3,2)
    // d² = 1, 2, 1, 1, 2, 1
    let g = Coloring::from_vec(4, vec![1, 0, 1, 1, 0, 1]);
    let sys = cm_system(&g);
    assert!(!cm_feasible(&sys, &params()).is_infeasible());
}

#[test]
fn k23_shadow_solution_is_retained_and_killed_combinatorially() {
    // K₂,₃ monocromático en 5 puntos: dos "centros" (0,1) unidos a
    // 2,3,4 por color 0; el resto color 1. Geométricamente imposible
    // (dos circunferencias del mismo radio ∩ en ≤ 2 puntos), PERO el
    // sistema CM CERRADO tiene una solución sombra en el borde
    // `y₁ = 0` (centros coincidentes + hojas coincidentes degenera a 2
    // puntos, todo CM₃/CM₄ se satisface) ⇒ E3 NO puede refutarlo y
    // debe retener (documenta §2.5 "soluciones sombra"). El que lo
    // mata es el filtro combinatorio K₂,₃ — complementariedad de las
    // dos familias de filtros.
    // pares: (1,0) (2,0) (2,1) (3,0) (3,1) (3,2) (4,0) (4,1) (4,2) (4,3)
    let v = vec![
        1, // (1,0): centro-centro
        0, 0, // (2,0), (2,1)
        0, 0, 1, // (3,0), (3,1), (3,2)
        0, 0, 1, 1, // (4,0), (4,1), (4,2), (4,3)
    ];
    let g = Coloring::from_vec(5, v);
    let sys = cm_system(&g);
    let verdict = cm_feasible(
        &sys,
        &BnbParams {
            max_nodes: 50_000,
            max_coord_depth: 30,
        },
    );
    assert!(
        !verdict.is_infeasible(),
        "E3 refutó un sistema con solución real cerrada (sombra y₁=0): UNSOUND"
    );
    // el filtro combinatorio sí lo mata
    use fewdist::filters::{passes, K23Free};
    assert!(!passes(&g, &K23Free));
}

#[test]
fn certificate_roundtrip_and_tamper_detection() {
    let g = Coloring::from_vec(4, vec![0; 6]);
    let sys = cm_system(&g);
    let Verdict::Infeasible(cert) = cm_feasible(&sys, &params()) else {
        panic!("esperaba infactible");
    };
    // serialización ida y vuelta
    let bytes = cert.to_bytes();
    let back = Certificate::from_bytes(&bytes).expect("deserializa");
    assert_eq!(back, cert);
    assert!(verify_certificate(&sys, &back));
    // bytes truncados no deserializan
    if bytes.len() > 1 {
        assert!(Certificate::from_bytes(&bytes[..bytes.len() - 1]).is_none());
    }
    // certificado adulterado: reclamar violación de una restricción
    // inexistente no verifica
    let fake = Certificate {
        root: CertNode::Violated(9999),
    };
    assert!(!verify_certificate(&sys, &fake));
    // reclamar EmptySimplex en la raíz (que sí toca Σ=1) no verifica
    let fake2 = Certificate {
        root: CertNode::EmptySimplex,
    };
    assert!(!verify_certificate(&sys, &fake2));
}

#[test]
fn certificates_of_a_level_batch_all_verify() {
    // lote realista: correr E3 sobre los canónicos s=3 de n=5 (34) y
    // verificar TODOS los certificados de los descartados
    use fewdist::orderly::generate;
    let levels = generate(3, 5, &[]);
    let mut killed = 0;
    for g in &levels[3] {
        let sys = cm_system(g);
        if let Verdict::Infeasible(cert) = cm_feasible(&sys, &params()) {
            assert!(verify_certificate(&sys, &cert), "cert inválido para {:?}", g.vec());
            killed += 1;
        }
    }
    // sanidad: E3 mata algo pero no todo en n=5 (E₅(≤3) existe:
    // p.ej. R5 con 2 distancias)
    assert!(killed > 0, "E3 no mató nada en s=3 n=5");
    assert!(killed < levels[3].len(), "E3 mató todo en s=3 n=5");
}

#[test]
fn budget_exhaustion_returns_unknown_not_panic() {
    // presupuesto ridículo: debe retener (sound), nunca descartar
    let g = Coloring::from_vec(5, vec![0, 1, 1, 1, 1, 0, 1, 1, 0, 1]);
    let sys = cm_system(&g);
    let v = cm_feasible(
        &sys,
        &BnbParams {
            max_nodes: 3,
            max_coord_depth: 30,
        },
    );
    assert!(!v.is_infeasible());
}
