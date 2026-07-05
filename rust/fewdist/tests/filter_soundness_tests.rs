//! Soundness de los filtros (plan de verificación V2, parte de filtros):
//! ningún filtro puede eliminar una configuración realizable conocida.
//!
//! Casos: las 15 clases de E₈(4) (16 entradas de
//! `132/literature/eight_point_four_distance.json`, Shinohara 2008) y
//! las 4 clases de E₉(4) (`nine_point_four_distance.json`, E-F 1996),
//! con edge-colorings derivados de las coordenadas exactas en
//! `fewdist::known` (aritmética `distgeom`, sin flotantes).
//!
//! Los perfiles esperados están transcriptos de los JSON; que la
//! derivación geométrica reproduzca EXACTAMENTE los 20 perfiles
//! publicados valida la transcripción de coordenadas.

use std::collections::HashMap;

use fewdist::canon::canonical_form;
use fewdist::colorgraph::{num_edges, Coloring};
use fewdist::filters::{passes, Concyclic, Filter, K23Free, K4Free};
use fewdist::known::{e8_configs, e9_configs, KnownConfig};

/// (id, perfil por distancia decreciente) — transcripto de los JSON.
const E8_EXPECTED: [(&str, [usize; 4]); 16] = [
    ("R8", [4, 8, 8, 8]),
    ("R7plus", [7, 7, 7, 7]),
    ("SQ4", [2, 12, 2, 12]),
    ("R9-1", [7, 7, 7, 7]),
    ("B9-del-center", [4, 7, 7, 10]),
    ("B9-del-axialvertex-near", [4, 6, 7, 11]),
    ("B9-del-hexvertex-adj1", [4, 5, 7, 12]),
    ("B9-del-hexvertex-far", [3, 5, 7, 13]),
    ("B9-del-axialvertex-opposite", [2, 6, 7, 13]),
    ("B9-del-starpoint", [2, 5, 7, 14]),
    ("A9-del-corner", [5, 4, 7, 12]),
    ("A9-del-tip", [3, 5, 7, 13]),
    ("A9-del-inner", [6, 5, 7, 10]),
    ("T9-del-inner", [6, 5, 14, 3]),
    ("T9-del-intermediate", [5, 4, 14, 5]),
    ("T9-del-big", [3, 5, 14, 6]),
];

const E9_EXPECTED: [(&str, [usize; 4]); 4] = [
    ("R9", [9, 9, 9, 9]),
    ("B", [4, 7, 9, 16]),
    ("A", [6, 6, 9, 15]),
    ("T", [6, 6, 18, 6]),
];

fn all_known() -> Vec<KnownConfig> {
    let mut v = e8_configs();
    v.extend(e9_configs());
    v
}

#[test]
fn derived_profiles_match_literature_json() {
    let e8 = e8_configs();
    assert_eq!(e8.len(), E8_EXPECTED.len());
    for (cfg, (id, profile)) in e8.iter().zip(E8_EXPECTED) {
        assert_eq!(cfg.id, id);
        assert_eq!(cfg.coloring.n(), 8, "{id}");
        assert_eq!(cfg.profile, profile, "perfil de {id}");
    }
    let e9 = e9_configs();
    assert_eq!(e9.len(), E9_EXPECTED.len());
    for (cfg, (id, profile)) in e9.iter().zip(E9_EXPECTED) {
        assert_eq!(cfg.id, id);
        assert_eq!(cfg.coloring.n(), 9, "{id}");
        assert_eq!(cfg.profile, profile, "perfil de {id}");
    }
}

/// Filtro sound ⇒ pasa en la config completa Y en todos sus prefijos
/// canónicos (subconjuntos inducidos de puntos, también realizables) —
/// es exactamente como se usa el filtro dentro de orderly generation.
fn assert_sound_on_known(f: &dyn Filter) {
    for cfg in all_known() {
        assert!(
            passes(&cfg.coloring, f),
            "filtro {} elimina la config realizable {}",
            f.name(),
            cfg.id
        );
        let cf = canonical_form(&cfg.coloring);
        for k in 2..=cf.n() {
            let prefix = Coloring::from_vec(k, cf.vec()[..num_edges(k)].to_vec());
            assert!(
                passes(&prefix, f),
                "filtro {} elimina el prefijo k={} de {}",
                f.name(),
                k,
                cfg.id
            );
        }
    }
}

#[test]
fn k4free_does_not_kill_known_realizables() {
    assert_sound_on_known(&K4Free);
}

#[test]
fn k23free_does_not_kill_known_realizables() {
    assert_sound_on_known(&K23Free);
}

#[test]
fn concyclic_does_not_kill_known_realizables() {
    assert_sound_on_known(&Concyclic);
}

#[test]
fn e8_canonical_collisions_are_exactly_the_expected_two() {
    // Módulo Sₙ × S_s las 16 entradas colapsan en 14 candidate graphs:
    // 1. B9-del-hexvertex-far ≅ A9-del-tip: congruentes como conjuntos
    //    de puntos (documentado en el JSON) ⇒ mismo coloring, seguro.
    // 2. T9-del-inner ~ T9-del-big: NO congruentes (el JSON lo
    //    certifica), pero sus colorings sin etiquetar son isomorfos —
    //    el cociente por S_s olvida qué distancia porta cada clase.
    //    Un mismo candidate graph puede certificar a ≥ 2 clases de
    //    similitud en la hoja (como en S–Ö: un candidato, varias
    //    soluciones reales y(α)). Las 15 clases quedan cubiertas.
    let mut groups: HashMap<Vec<u8>, Vec<&'static str>> = HashMap::new();
    for cfg in e8_configs() {
        let cf = canonical_form(&cfg.coloring);
        groups.entry(cf.vec().to_vec()).or_default().push(cfg.id);
    }
    assert_eq!(groups.len(), 14);
    let mut collisions: Vec<Vec<&str>> = groups.into_values().filter(|ids| ids.len() > 1).collect();
    for ids in collisions.iter_mut() {
        ids.sort_unstable();
    }
    collisions.sort();
    assert_eq!(
        collisions,
        vec![
            vec!["A9-del-tip", "B9-del-hexvertex-far"],
            vec!["T9-del-big", "T9-del-inner"],
        ]
    );
}

#[test]
fn e9_canonical_colorings_are_pairwise_distinct() {
    let mut forms: Vec<Vec<u8>> = e9_configs()
        .iter()
        .map(|cfg| canonical_form(&cfg.coloring).vec().to_vec())
        .collect();
    forms.sort();
    forms.dedup();
    assert_eq!(forms.len(), 4);
}
