//! Tests de `leafcert::verify` (diseño `phase-c-design.md` §2.6 items
//! 1(iii)/1(iv)/2): verificación EXACTA de candidatos, completitud por
//! eliminación, filtro exacto y descarte de sombras con certificado de
//! igualdad. Cero flotantes en el camino de decisión.

use fewdist::algnum::IntPoly;
use fewdist::bnb::{UnknownInfo, UnknownReason};
use fewdist::colorgraph::Coloring;
use fewdist::dyadic::Dyadic;
use fewdist::known::e7_configs;
use fewdist::leafcert::solve::{CoordCandidate, LeafCandidate};
use fewdist::leafcert::verify::{
    verify_candidate, verify_leaf, DiscardReason, VerifyOpts, VerifyVerdict,
};
use num_bigint::BigInt;

/// `UnknownInfo` de relleno (el campo `box_hint` de `LeafCandidate` no
/// interviene en la verificación exacta — sólo el minpoly + aproximación).
fn dummy_hint(nvars: usize) -> UnknownInfo {
    UnknownInfo {
        reason: UnknownReason::NodeBudget,
        nodes_used: 0,
        d: 0,
        lo: vec![0; nvars],
        hi: vec![1; nvars],
    }
}

fn dy(num: i64, exp: i64) -> Dyadic {
    Dyadic::new(BigInt::from(num), exp)
}

/// Candidato de coordenada RACIONAL de valor `val` (minpoly `t − val`).
fn rat_coord(val: i64) -> CoordCandidate {
    CoordCandidate {
        minpoly: Some(IntPoly::from_i64(&[-val, 1])),
        approx: dy(val, 0),
    }
}

/// R₇ (heptágono regular, `e7_configs`): el candidato con los minpolys
/// cúbicos conocidos de las razones de distancia² debe verificar EXACTO
/// (todas las `CM₄ = 0` en `Q(α)`) y salir aceptado (positivo, distinto).
#[test]
fn r7_verifica_exacto() {
    let g = &e7_configs()[0].coloring;
    assert_eq!(g.num_colors(), 3);
    // color0 = diámetro (deshomogeneizado a 1); razones color1/color0 y
    // color2/color0, con minpolys cúbicos del subcuerpo real de Q(ζ₇).
    let cand = LeafCandidate {
        coords: vec![
            CoordCandidate {
                minpoly: Some(IntPoly::from_i64(&[-1, 1])),
                approx: dy(1, 0),
            },
            CoordCandidate {
                minpoly: Some(IntPoly::from_i64(&[-1, 5, -6, 1])), // t³−6t²+5t−1
                approx: dy(2634, -12),                             // ≈ 0.6431
            },
            CoordCandidate {
                minpoly: Some(IntPoly::from_i64(&[-1, 6, -5, 1])), // t³−5t²+6t−1
                approx: dy(811, -12),                              // ≈ 0.1980
            },
        ],
        box_hint: dummy_hint(2),
    };

    let sol = verify_candidate(g, &cand, &VerifyOpts::default())
        .expect("R₇ es un candidato verificable");
    assert!(sol.eqs_ok, "todas las CM₄ deben anularse EXACTO en Q(α)");
    assert!(sol.positive, "distancias² positivas");
    assert!(sol.distinct, "tres distancias distintas");
    assert!(sol.accepted, "R₇ realizable ⇒ aceptado");
    assert_eq!(sol.field.degree(), 3, "cuerpo cúbico");

    // Vía hoja: al menos una solución aceptada ⇒ Realizable. El censo por
    // eliminación (COMPLETO tras el arreglo del gap V3) recupera las TRES
    // representantes conjugadas de Galois de R₇ (el cuerpo es el subcuerpo
    // real cúbico de Q(ζ₇), totalmente real: 3 embeddings reales), todas
    // CONGRUENTES entre sí (mismo multiset de razones de distancia²
    // {1, ~0.643, ~0.198}, permutado por color) ⇒ una única clase R₇. La
    // solución del candidato adivinado está entre ellas.
    let rep = verify_leaf(g, std::slice::from_ref(&cand), &VerifyOpts::default());
    assert_eq!(rep.verdict, VerifyVerdict::Realizable);
    assert!(!rep.solutions.is_empty(), "el censo lista la(s) solución(es)");
    assert!(
        rep.solutions.iter().any(|s| {
            s.accepted && s.field.degree() == 3 && {
                // y = (1, ~0.643, ~0.198): color0 diámetro (mayor).
                s.field.cmp(&s.y[0], &s.y[1]) == std::cmp::Ordering::Greater
                    && s.field.cmp(&s.y[1], &s.y[2]) == std::cmp::Ordering::Greater
            }
        }),
        "la representante con color0 = diámetro (R₇ canónica) está en el censo"
    );
}

/// Hoja sintética INFACTIBLE: 5 puntos, una arista de un color y las otras
/// nueve del otro (9 distancias iguales entre 5 puntos ⇒ imposible en el
/// plano). La eliminación certifica completitud y NO hay solución real
/// válida ⇒ veredicto `Infeasible` (refutada por eliminación, sin
/// necesidad de candidatos).
#[test]
fn infactible_refutada_por_eliminacion() {
    // K₅ con una sola arista distinta (single-edge coloring).
    let v = vec![0u8, 1, 1, 1, 1, 1, 1, 1, 1, 1];
    let g = Coloring::from_vec(5, v);
    assert_eq!(g.num_colors(), 2);

    let rep = verify_leaf(&g, &[], &VerifyOpts::default());
    assert!(rep.complete, "s=2 ⇒ eliminación completa (sin levantado)");
    assert!(rep.solutions.is_empty(), "no hay solución real válida");
    assert_eq!(rep.verdict, VerifyVerdict::Infeasible);
}

/// Hoja sintética SOMBRA: 4 puntos colineales `0,1,2,3` cuyos tres pares a
/// distancia² 1 reciben colores DISTINTOS (0,1,2). La solución exacta
/// colapsa esos colores (`y₀ = y₁ = y₂ = 1`): menos de `s` distancias
/// distintas ⇒ se descarta con certificado de igualdad exacta.
#[test]
fn sombra_descartada_por_igualdad_exacta() {
    // eidx: (1,0)=1,(2,0)=4,(2,1)=1,(3,0)=9,(3,1)=4,(3,2)=1
    // colores: 0, 3, 1, 4, 3, 2  (colores 0/1/2 = distancia² 1; 3=4; 4=9)
    let v = vec![0u8, 3, 1, 4, 3, 2];
    let g = Coloring::from_vec(4, v);
    assert_eq!(g.num_colors(), 5);

    let cand = LeafCandidate {
        coords: vec![
            rat_coord(1),
            rat_coord(1),
            rat_coord(1),
            rat_coord(4),
            rat_coord(9),
        ],
        box_hint: dummy_hint(4),
    };

    // Verificación de candidato: satisface CM₄ EXACTO pero NO es distinta.
    let sol = verify_candidate(&g, &cand, &VerifyOpts::default())
        .expect("candidato consistente con el sistema");
    assert!(sol.eqs_ok, "las CM₄ se anulan (config colineal real)");
    assert!(sol.positive);
    assert!(!sol.distinct, "sombra: hay coordenadas iguales");
    assert!(!sol.accepted);

    // Vía hoja: descarte con certificado de sombra (par exacto de colores
    // iguales).
    let rep = verify_leaf(&g, std::slice::from_ref(&cand), &VerifyOpts::default());
    assert!(rep.solutions.is_empty(), "una sombra no se acepta");
    let shadow = rep
        .discards
        .iter()
        .find_map(|d| match d.reason {
            DiscardReason::Shadow { color_a, color_b } => Some((color_a, color_b)),
            _ => None,
        })
        .expect("debe haber un certificado de sombra");
    // El primer par igual es (0,1) (colores 0 y 1, ambos distancia² 1).
    assert_eq!(shadow, (0, 1));
}

/// REGRESIÓN (censo load-bearing por eliminación, diseño §2.6-1(iv),
/// contrato §4.1 pasos 4-6): una hoja REALIZABLE cuyo censo lo aporta la
/// eliminación (NO los candidatos adivinados) debe listar la clase en
/// `solutions`, no reducirla a un booleano. Cuadrado (n=4, `s_used=2`):
/// lados color 0, diagonales color 1; única solución real `y = [1, 2]`
/// (diagonal²/lado² = 2), racional, positiva, distinta. Sin candidatos
/// adivinados, `elim_solutions` la despeja EXACTO; el veredicto
/// `Realizable` DEBE venir acompañado de la solución en el censo.
#[test]
fn censo_por_eliminacion_sin_candidatos() {
    // eidx n=4: (1,0),(2,0),(2,1),(3,0),(3,1),(3,2).
    // cuadrado 0-1-2-3: lados (1,0)(2,1)(3,2)(3,0)=0, diagonales (2,0)(3,1)=1.
    let g = Coloring::from_vec(4, vec![0u8, 1, 0, 0, 1, 0]);
    assert_eq!(g.num_colors(), 2);

    let rep = verify_leaf(&g, &[], &VerifyOpts::default());
    assert!(rep.complete, "s_used=2 ⇒ eliminación completa");
    assert_eq!(rep.verdict, VerifyVerdict::Realizable);
    assert!(
        !rep.solutions.is_empty(),
        "el censo NO puede perder la clase que halló la eliminación: {rep:?}"
    );
    let sol = rep
        .solutions
        .iter()
        .find(|s| s.accepted)
        .expect("una solución aceptada en el censo");
    assert!(sol.eqs_ok && sol.positive && sol.distinct);
    assert_eq!(sol.y.len(), 2);
    // y = [1, 2]: diagonal²/lado² = 2 EXACTO (comparación en el cuerpo).
    let two = sol.field.from_rational(num_rational::BigRational::from(BigInt::from(2)));
    assert_eq!(
        sol.field.cmp(&sol.y[1], &two),
        std::cmp::Ordering::Equal,
        "diagonal²/lado² = 2"
    );
}

/// Un candidato con un minpoly ADIVINADO incorrecto (raíz espuria) NO
/// verifica: las CM₄ no se anulan ⇒ `Err(EqsFail)`.
#[test]
fn candidato_espurio_rechazado() {
    let g = &e7_configs()[0].coloring;
    let bad = LeafCandidate {
        coords: vec![
            CoordCandidate {
                minpoly: Some(IntPoly::from_i64(&[-1, 1])),
                approx: dy(1, 0),
            },
            // minpoly incorrecto para la coordenada (t − 1/2).
            CoordCandidate {
                minpoly: Some(IntPoly::from_i64(&[-1, 2])),
                approx: dy(1, -1),
            },
            CoordCandidate {
                minpoly: Some(IntPoly::from_i64(&[-1, 3])),
                approx: dy(1, -2),
            },
        ],
        box_hint: dummy_hint(2),
    };
    let res = verify_candidate(g, &bad, &VerifyOpts::default());
    assert_eq!(res.err(), Some(DiscardReason::EqsFail));
}

