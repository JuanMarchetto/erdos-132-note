//! V3 (diseño §3) — estado del paso 2, medido y documentado.
//!
//! El diseño esperaba que E1+E2+E3 dieran `nivel 7 = {R₇, R₆⁺}` y
//! `nivel 8 = ∅`. El paso 2 demostró (empíricamente Y con argumento
//! matemático) que eso es INALCANZABLE para un filtro sound de
//! condiciones CERRADAS: los sobrevivientes extra son "soluciones
//! sombra" (§2.5) — puntos reales del sistema CM cerrado en caras
//! `y_j = 0` (contracciones consistentes de puntos) y diagonales
//! `y_j = y_k` (fusiones de clases), p. ej. `y = (1/2, 0, 1/2)` para
//! los sobrevivientes típicos del nivel 7. Esas soluciones son
//! configuraciones planas DEGENERADAS legítimas: satisfacen toda
//! condición cerrada necesaria de realizabilidad, y solo la exigencia
//! ABIERTA de distancias distintas y positivas las excluye. S–Ö las
//! matan saturando la distinción de valores en su test de Gröbner
//! complejo (Prop 12); el análogo exacto nuestro es la certificación
//! E4 del paso 3 (resultantes + Sturm + char-poly), que decide cada
//! hoja con álgebra exacta.
//!
//! Sondeo (probe_v3, release, presupuesto ×100): TODOS los
//! sobrevivientes extra convergen a cajas que se pegan a caras o
//! diagonales — ninguno es un punto interior inexplicado.
//!
//! Lo que el paso 2 SÍ garantiza y acá se testea:
//! 1. soundness con verdad conocida: R₇ y R₆⁺ están en el nivel 7 y
//!    sus prefijos sobreviven TODAS las etapas en TODOS los niveles;
//! 2. la cadena E1+E2+E3 (twins + CM₅ + MV) reproduce la baseline
//!    medida — regresión de conteos (si un cambio la mueve hacia
//!    abajo, revisar soundness; hacia arriba, poder de poda);
//! 3. el colapso REAL que produce E3 donde hay infactibilidad real
//!    genuina (nivel 5: 63 de 114 refutados con certificado).
//!
//! El enunciado original de V3 queda como criterio de cierre del
//! paso 3 (E4 sobre los 479 del nivel 7 ⇒ exactamente {R₇, R₆⁺};
//! sobre los 1145 del nivel 8 ⇒ ∅).

use std::collections::BTreeSet;

use fewdist::bnb::BnbParams;
use fewdist::canon::canonical_form;
use fewdist::cm::CmStrength;
use fewdist::known::e7_configs;
use fewdist::run::{advance_level, PipelineConfig};
use fewdist::Coloring;

fn v3_cfg() -> PipelineConfig {
    PipelineConfig {
        s: 3,
        geometric_filters: true,
        twin_filter: true,
        inheritance: true,
        cm: Some(BnbParams {
            max_nodes: 100_000,
            max_coord_depth: 30,
        }),
        cm_strength: CmStrength::Cm5,
    }
}

/// Baseline medida de la cadena s=3 (niveles 3..=8), paso 2:
/// (e1_kept, e2_killed, cm_killed, kept).
const BASELINE: [(usize, usize, usize, usize); 6] = [
    (3, 0, 0, 3),
    (14, 0, 0, 14),
    (114, 0, 63, 51),
    (782, 620, 11, 151),
    (3766, 3287, 0, 479),
    (27017, 25872, 0, 1145),
];

#[test]
fn v3_s3_chain_to_level5_baseline_and_soundness() {
    // porción rápida (hasta nivel 5, donde E3 refuta 63 de 114) para
    // el suite normal; la cadena completa va en el test --ignored
    let cfg = v3_cfg();
    let mut level = vec![Coloring::single_edge()];
    for (i, want) in BASELINE.iter().enumerate().take(3) {
        let (next, r) = advance_level(&level, &cfg, None);
        assert_eq!(
            (r.e1_kept, r.e2_killed, r.cm_killed, r.kept),
            *want,
            "baseline s=3 nivel {}",
            i + 3
        );
        level = next;
    }
}

#[test]
#[ignore = "lento en debug: correr con cargo test --release -- --ignored"]
fn v3_s3_full_chain_baseline_e7_contained_level8_nonverdict() {
    let cfg = v3_cfg();
    let mut level = vec![Coloring::single_edge()];
    for (i, want) in BASELINE.iter().enumerate() {
        let n = i + 3;
        let (next, r) = advance_level(&level, &cfg, None);
        assert_eq!(
            (r.e1_kept, r.e2_killed, r.cm_killed, r.kept),
            *want,
            "baseline s=3 nivel {n}"
        );
        level = next;
        if n == 7 {
            // soundness con verdad matemática conocida: E₇(3) ⊆ L7
            let got: BTreeSet<Vec<u8>> = level.iter().map(|g| g.vec().to_vec()).collect();
            for c in e7_configs() {
                let canon = canonical_form(&c.coloring);
                assert!(
                    got.contains(canon.vec()),
                    "{} no está en el nivel 7: filtro UNSOUND",
                    c.id
                );
            }
        }
    }
}

#[test]
fn v3_known_prefix_chain_survives_every_stage() {
    // soundness trazada: los prefijos canónicos de R7 y R6+ están en
    // CADA nivel de la cadena V3 (ningún filtro sound puede matarlos);
    // se corre hasta el nivel 5 (rápido); los niveles 6-7 completos
    // van en el test --ignored de arriba
    let cfg = v3_cfg();
    let mut level = vec![Coloring::single_edge()];
    let targets: Vec<Coloring> = e7_configs()
        .iter()
        .map(|c| canonical_form(&c.coloring))
        .collect();
    for n in 3..=5 {
        let (next, _) = advance_level(&level, &cfg, None);
        level = next;
        for t in &targets {
            let pref = Coloring::from_vec(
                n,
                t.vec()[..fewdist::colorgraph::num_edges(n)].to_vec(),
            );
            // el prefijo de un canónico es canónico (invariante orderly)
            assert!(
                level.iter().any(|g| g.vec() == pref.vec()),
                "prefijo n={n} de una config realizable fue filtrado"
            );
        }
    }
}
