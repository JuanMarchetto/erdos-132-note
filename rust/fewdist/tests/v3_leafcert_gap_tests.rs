//! Regresión V3 (paso 3) — cierre del GAP de completitud del censo que
//! bloqueaba el gate V3.
//!
//! HISTORIA: la corrida s=3 fresca daba nivel 7 = realizable=1,
//! infeasible=115, UNDECIDED=363 (el gate exige realizable=2 {R₇,R₆⁺} y
//! undecided=0). Causa raíz REAL (diagnosticada aquí): el resultante de la
//! eliminación es a menudo REDUCIBLE (p. ej. `t²−3t = t(t−3)`, raíces
//! racionales), y el censo construía `Q[t]/(rsf)` — que NO es un cuerpo
//! cuando `rsf` factoriza — cayendo en `AlgError::ZeroDivisor` al invertir.
//! Eso envenenaba el censo (`elim_solutions → None` ⇒ `complete = false`),
//! dejando `Undecided` toda hoja con resultante reducible aunque su única
//! solución real fuese una sombra (⇒ debía ser `Infeasible`), y perdiendo
//! la solución RACIONAL de R₆⁺ (⇒ debía ser `Realizable`).
//!
//! ARREGLO (`elim.rs`): (i) `minpoly_of_root` construye el cuerpo GENUINO de
//! cada raíz (factor lineal para raíces racionales de un resultante
//! reducible ⇒ `Q`; factor irreducible verificado por LLL para las
//! irracionales) — nunca `Q[t]/(reducible)`; (ii) levantado triangular por
//! gcd sobre `Q(α)` (`solve_system`), robusto a proyecciones no separantes
//! vía reintento de cambio de coordenadas. El censo queda COMPLETO y exacto.
//!
//! Estas regresiones FIJAN el comportamiento ARREGLADO (censo completo +
//! veredicto correcto) al nivel de `elim`/`verify` (rápido y determinista;
//! sin `solve_leaf`, que es el cuello numérico y no hace falta para el
//! veredicto del censo).

use fewdist::algnum::{sturm_isolate, NumberField};
use fewdist::cm::{cm_system_with, CmStrength};
use fewdist::colorgraph::Coloring;
use fewdist::elim::{dehomogenize, eliminate, solve_system, ElimOpts, LiftBudget, MPoly};
use fewdist::known::e7_configs;
use fewdist::leafcert::verify::{verify_leaf, VerifyOpts, VerifyVerdict};

/// Sistema CM de la hoja, deshomogeneizado a `s_used − 1` variables (igual
/// que `verify::elim_solutions`).
fn leaf_eqs(g: &Coloring) -> (usize, Vec<MPoly>) {
    let s_used = g.num_colors();
    let sys = cm_system_with(g, CmStrength::Cm4);
    let eqs: Vec<MPoly> = sys
        .eqs
        .iter()
        .map(|p| dehomogenize(p, s_used))
        .filter(|p| !p.terms.is_empty())
        .collect();
    (s_used - 1, eqs)
}

/// Hoja s=3 nivel 7 cuya única solución real es una SOMBRA y cuyo resultante
/// bajo la proyección identidad es REDUCIBLE (`t²−3t`): antes envenenaba el
/// censo (`ZeroDivisor`) ⇒ `Undecided`. Ahora el censo es completo.
const SHADOW_LEAF: [u8; 21] = [
    0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 2, 0, 1, 1, 2, 0, 2, 0, 2,
];

/// Hoja s=3 nivel 7 con resultante de raíz racional (contraste sano).
const INFEASIBLE_LEAF: [u8; 21] = [
    0, 0, 0, 0, 1, 2, 0, 2, 1, 0, 1, 0, 2, 2, 0, 1, 2, 1, 1, 2, 0,
];

/// El resultante bajo la proyección identidad es efectivamente REDUCIBLE
/// (`t²−3t`, dos raíces RACIONALES), el caso exacto que rompía el censo.
#[test]
fn resultante_reducible_es_el_caso_del_gap() {
    let g = Coloring::from_vec(7, SHADOW_LEAF.to_vec());
    let (nvars, eqs) = leaf_eqs(&g);
    let picked: Vec<usize> = (0..nvars).collect();
    let er = eliminate(&eqs, &picked, nvars, &ElimOpts { max_retries: 0, seed: 1 })
        .expect("eliminación identidad ok");
    let rsf = er.resultant.squarefree_part();
    assert_eq!(rsf.degree(), 2, "resultante de grado 2 bajo identidad");
    let roots = sturm_isolate(&rsf);
    assert_eq!(roots.len(), 2, "dos raíces reales");
    // ambas raíces son RACIONALES ⇒ `rsf` reducible ⇒ `Q[t]/(rsf)` NO es un
    // cuerpo (era la fuente del `ZeroDivisor`).
    for root in &roots {
        assert!(
            fewdist::algnum::rational_roots(&rsf)
                .iter()
                .any(|q| root.cmp_rational(q) == std::cmp::Ordering::Equal),
            "cada raíz del resultante reducible es racional"
        );
        // construir `Q[t]/(rsf)` directamente da un cuerpo de grado 2 con
        // minpoly reducible: exactamente lo que `minpoly_of_root` evita.
        let bad = NumberField::new(root.poly.clone(), root.interval.clone()).unwrap();
        assert_eq!(bad.degree(), 2, "Q[t]/(rsf) reducible tiene grado 2 (no es Q)");
    }
}

/// GAP CERRADO: el censo por eliminación de la hoja sombra ahora es
/// COMPLETO (antes `Err`/`None`) — construye cuerpos genuinos por raíz.
#[test]
fn censo_de_la_hoja_sombra_es_completo() {
    let g = Coloring::from_vec(7, SHADOW_LEAF.to_vec());
    let (nvars, eqs) = leaf_eqs(&g);
    let census = solve_system(
        &eqs,
        nvars,
        &ElimOpts { max_retries: 8, seed: 1 },
        &LiftBudget::default(),
    );
    assert!(
        census.is_ok(),
        "censo completo (sin ZeroDivisor por resultante reducible): {:?}",
        census.err()
    );
}

/// GAP CERRADO: la hoja sombra certifica `Infeasible` (censo completo, sin
/// solución real positiva/distinta) — antes `Undecided`. Vía censo puro
/// (`verify_leaf` con 0 candidatos): el veredicto NO depende de `solve_leaf`.
#[test]
fn hoja_sombra_certifica_infeasible() {
    let g = Coloring::from_vec(7, SHADOW_LEAF.to_vec());
    let rep = verify_leaf(&g, &[], &VerifyOpts::default());
    assert!(rep.complete, "censo COMPLETO tras el arreglo");
    assert!(rep.solutions.is_empty(), "ninguna solución real aceptada");
    assert_eq!(
        rep.verdict,
        VerifyVerdict::Infeasible,
        "refutada por eliminación (antes Undecided)"
    );
}

/// Contraste sano: la hoja con resultante de raíz racional también cierra
/// `Infeasible` con censo completo.
#[test]
fn hoja_racional_certifica_infeasible() {
    let g = Coloring::from_vec(7, INFEASIBLE_LEAF.to_vec());
    let rep = verify_leaf(&g, &[], &VerifyOpts::default());
    assert!(rep.complete, "censo completo");
    assert!(rep.solutions.is_empty());
    assert_eq!(rep.verdict, VerifyVerdict::Infeasible);
}

/// R₆⁺ (hexágono + centro): su solución realizable es RACIONAL. Antes una
/// raíz sombra hermana envenenaba el censo (⇒ `Undecided`); ahora el censo
/// completo RECUPERA la solución racional ⇒ `Realizable` — vía censo puro,
/// sin depender de que `solve_leaf` la adivine. Este es el segundo
/// realizable que faltaba (realizable=1 → 2).
#[test]
fn r6plus_realizable_por_censo() {
    let g = &e7_configs()[1].coloring; // R6plus
    assert_eq!(g.num_colors(), 3);
    let rep = verify_leaf(g, &[], &VerifyOpts::default());
    assert!(rep.complete, "censo completo");
    assert_eq!(
        rep.verdict,
        VerifyVerdict::Realizable,
        "el censo recupera la solución racional de R₆⁺"
    );
    assert!(
        rep.solutions.iter().any(|s| s.accepted),
        "una solución aceptada (positiva, distinta) en el censo"
    );
}

/// R₇ (heptágono regular): realizable, cuerpo cúbico genuino (subcuerpo real
/// de Q(ζ₇)) — el censo lo levanta con fibra de grado 1 sobre `Q(α)` genuino
/// (nunca fue el caso roto, pero fija que el arreglo no lo rompe).
#[test]
fn r7_realizable_por_censo() {
    let g = &e7_configs()[0].coloring; // R7
    let rep = verify_leaf(g, &[], &VerifyOpts::default());
    assert!(rep.complete, "censo completo");
    assert_eq!(rep.verdict, VerifyVerdict::Realizable);
    assert!(rep.solutions.iter().any(|s| s.accepted));
}
