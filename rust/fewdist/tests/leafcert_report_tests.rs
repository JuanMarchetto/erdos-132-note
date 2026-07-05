//! Tests e2e de `leafcert::report` (orquestación completa solve → verify
//! → cert → perfil/ventanas + persistencia JSON + reanudabilidad,
//! contrato paso 3 §4.1-7, §4.7). Corrida chica CONOCIDA: el nivel 7
//! `{R6plus, R7}` de `known::e7_configs` (ambas realizables, planares,
//! contrato/diseño ya lo prueban en `leafcert_tests.rs`/`cert.rs`).

use std::fs;
use std::path::PathBuf;

use fewdist::cm::CmStrength;
use fewdist::known::e7_configs;
use fewdist::leafcert::{certify_level, LeafOpts, LeafVerdict};
use fewdist::run::{level_sha256, read_level_bin, LevelFile, LevelReport, PipelineConfig, RunDir};
use fewdist::sha256::sha256_hex;
use fewdist::Coloring;

/// Caso trivial RÁPIDO (n=2, 1 color, `nvars=0` en `solve_leaf`: ninguna
/// búsqueda de Newton) para probar orquestación + persistencia +
/// reanudabilidad sin pagar el costo del solver en cada corrida de
/// `cargo test`. Nivel `LevelFile` fabricado directo (sin pasar por
/// `RunDir`/`.bin`: sólo son datos, mismos tipos que produce
/// `read_level_bin`).
#[test]
fn certify_level_trivial_single_edge_e2e_y_reanudable() {
    let dir = tmp_dir("trivial");
    let g = Coloring::single_edge();
    let lf = LevelFile {
        s: 1,
        n: 2,
        sha256_hex: sha256_hex(g.vec()),
        colorings: vec![g],
    };
    let opts = LeafOpts::default();

    let summary1 = certify_level(&dir, &lf, &opts).expect("certificar nivel trivial");
    assert_eq!(summary1.total, 1);
    assert_eq!(summary1.computed, 1, "primera corrida computa la única hoja");
    assert_eq!(summary1.resumed, 0);
    assert_eq!(summary1.realizable, 1, "arista única: siempre realizable: {summary1:?}");
    assert_eq!(summary1.infeasible, 0);
    assert_eq!(summary1.undecided, 0);

    let cert_dir = dir.join("leafcerts").join("level_02");
    let files: Vec<_> = fs::read_dir(&cert_dir).unwrap().collect();
    assert_eq!(files.len(), 1);

    let summary2 = certify_level(&dir, &lf, &opts).expect("re-certificar nivel trivial");
    assert_eq!(summary2.computed, 0, "segunda corrida reanuda, no recomputa");
    assert_eq!(summary2.resumed, 1);
    assert_eq!(summary2.realizable, 1);

    let _ = fs::remove_dir_all(&dir);
}

/// REGRESIÓN (completitud 2.6-1(iv), contrato §4.1-6/§4.3): una hoja
/// realizable cuyo censo lo aporta SOLO la eliminación (los candidatos
/// adivinados no aceptan nada) debe salir `Realizable` con la clase
/// levantada a `LeafSolution` con embedding certificado — NO degradar a
/// `Undecided`. Cuadrado (n=4, `s_used=2`, lados color 0 / diagonales
/// color 1): `solve_leaf` no produce candidato aceptado, pero
/// `elim_solutions` despeja `y = [1, 2]` EXACTO y `certify_leaf` debe
/// emitirla como solución aceptada (PSD + rango ≤ 2).
#[test]
fn certify_leaf_cuadrado_realizable_por_eliminacion() {
    use fewdist::leafcert::certify_leaf;
    let g = Coloring::from_vec(4, vec![0u8, 1, 0, 0, 1, 0]);
    assert_eq!(g.num_colors(), 2);

    let report = certify_leaf(&g, 0, &LeafOpts::default());
    assert!(report.complete, "s_used=2 ⇒ eliminación completa");
    assert_eq!(report.verdict, LeafVerdict::Realizable, "{report:?}");
    let accepted = report
        .solutions
        .iter()
        .find(|s| s.accepted)
        .expect("clase realizable certificada, no Undecided");
    assert!(accepted.embed.psd, "embedding PSD");
    assert!(accepted.embed.rank_le, "rango ≤ 2 (plano)");
    assert_eq!(accepted.verified.y.len(), 2);
    // diagonal²/lado² = 2 EXACTO (comparación en el cuerpo).
    let f = &accepted.verified.field;
    let two = f.from_rational(num_rational::BigRational::from(num_bigint::BigInt::from(2)));
    assert_eq!(
        f.cmp(&accepted.verified.y[1], &two),
        std::cmp::Ordering::Equal,
        "diagonal²/lado² = 2"
    );
    // s_used = 2 ≠ 5 ⇒ ventanas no aplican.
    assert!(!accepted.window_t1);
    assert!(!accepted.window_t2);
}

/// Directorio temporal único por test (limpiado al final).
fn tmp_dir(name: &str) -> PathBuf {
    let mut p = std::env::temp_dir();
    p.push(format!(
        "fewdist_leafcert_report_test_{name}_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&p);
    p
}

/// Persiste `level_07.bin` con las dos hojas conocidas `R6plus`/`R7` de
/// `e7_configs` (mismo estilo que `run.rs`: vía `RunDir::save_level`,
/// magic/hash reales — no un `.bin` fabricado a mano).
fn build_known_level(dir: &std::path::Path) {
    let cfg = PipelineConfig {
        s: 3,
        geometric_filters: false,
        twin_filter: false,
        inheritance: false,
        cm: None,
        cm_strength: CmStrength::Cm4,
    };
    let rundir = RunDir::open(dir, &cfg).expect("abrir rundir");
    let configs = e7_configs();
    let mut level: Vec<_> = configs
        .iter()
        .filter(|c| c.id == "R6plus" || c.id == "R7")
        .map(|c| c.coloring.clone())
        .collect();
    assert_eq!(level.len(), 2, "R6plus y R7 deben estar en e7_configs");
    level.sort();
    let sha = level_sha256(&level);
    let report = LevelReport {
        n: 7,
        e1_kept: level.len(),
        e2_killed: 0,
        cm_killed: 0,
        kept: level.len(),
        sha256_hex: sha,
        e1_ms: 0,
        e2_ms: 0,
        cm_ms: 0,
    };
    rundir
        .save_level(cfg.s, &level, &report)
        .expect("guardar nivel de prueba");
}

// NOTA DE PERFORMANCE: el pipeline completo `solve_leaf` (Newton
// multi-arranque, `SolveOpts` default con `bnb_params.max_nodes =
// 2_000_000`) tarda ~80s/hoja en debug (~7s en release) incluso para
// una hoja de n=7 — mismo costo ya presente (sin `#[ignore]`) en
// `leafcert_tests.rs`/`leafcert_verify_tests.rs` para estas mismas
// configuraciones; se mantiene el mismo criterio acá (no se oculta:
// verificado en verde en debug Y en release).
#[test]
fn certify_level_e2e_realizable_y_reanudable() {
    let dir = tmp_dir("basic");
    build_known_level(&dir);
    let level_bin = dir.join("levels").join("level_07.bin");
    let lf = read_level_bin(&level_bin).expect("leer nivel de prueba");
    assert_eq!(lf.colorings.len(), 2);

    let opts = LeafOpts::default();

    // ── primera corrida: computa las 2 hojas ──────────────────────
    let summary1 = certify_level(&dir, &lf, &opts).expect("certificar nivel");
    assert_eq!(summary1.total, 2);
    assert_eq!(summary1.computed, 2, "primera corrida computa TODO");
    assert_eq!(summary1.resumed, 0);
    assert_eq!(
        summary1.realizable, 2,
        "R6plus y R7 son planares conocidas: ambas deben salir realizables ({summary1:?})"
    );
    assert_eq!(summary1.infeasible, 0);
    assert_eq!(summary1.undecided, 0, "no debe haber hojas sin veredicto");

    // certs por hoja escritos (uno por índice lex).
    let cert_dir = dir.join("leafcerts").join("level_07");
    let mut files: Vec<_> = fs::read_dir(&cert_dir)
        .expect("leer dir de certs")
        .map(|e| e.unwrap().file_name().to_string_lossy().to_string())
        .collect();
    files.sort();
    assert_eq!(files.len(), 2, "un JSON por hoja: {files:?}");
    for name in &files {
        assert!(name.starts_with("leaf_"), "nombre inesperado: {name}");
        assert!(name.ends_with(".json"), "nombre inesperado: {name}");
    }
    let json0 = fs::read_to_string(cert_dir.join(&files[0])).expect("leer cert 0");
    assert!(json0.contains("\"format\":\"FEWDLC01\""));
    assert!(json0.contains("\"verdict\":\"realizable\""));

    // summary del nivel persistido.
    let summary_path = dir.join("leafcerts").join("level_07.summary.json");
    let summary_json = fs::read_to_string(&summary_path).expect("leer summary");
    assert!(summary_json.contains("\"realizable\":2"));

    // ── segunda corrida: reanuda TODO, mismos conteos ─────────────
    let summary2 = certify_level(&dir, &lf, &opts).expect("re-certificar nivel");
    assert_eq!(summary2.computed, 0, "segunda corrida no debe recomputar nada");
    assert_eq!(summary2.resumed, 2, "segunda corrida reanuda las 2 hojas");
    assert_eq!(summary2.realizable, summary1.realizable);
    assert_eq!(summary2.infeasible, summary1.infeasible);
    assert_eq!(summary2.undecided, summary1.undecided);
    assert_eq!(summary2.shadows, summary1.shadows);
    assert_eq!(summary2.level_sha256, summary1.level_sha256);

    let _ = fs::remove_dir_all(&dir);
}

/// Un veredicto `Realizable` exige `accepted` en al menos una solución
/// (`eqs_ok ∧ positive ∧ distinct ∧ psd ∧ rank_le`, contrato §4.3) — el
/// certificado persistido debe reflejarlo (`"accepted":true` en algún
/// elemento de `solutions`).
#[test]
fn certify_leaf_r7_da_solucion_aceptada_con_embedding() {
    use fewdist::leafcert::certify_leaf;
    let configs = e7_configs();
    let r7 = configs.iter().find(|c| c.id == "R7").expect("R7 presente");
    let opts = LeafOpts::default();
    let report = certify_leaf(&r7.coloring, 0, &opts);
    assert_eq!(report.verdict, LeafVerdict::Realizable, "{report:?}");
    assert!(
        report.solutions.iter().any(|s| s.accepted),
        "debe haber al menos una solución aceptada (eqs+embedding): {:?}",
        report.solutions
    );
    let accepted = report.solutions.iter().find(|s| s.accepted).unwrap();
    assert!(accepted.embed.psd);
    assert!(accepted.embed.rank_le);
    assert_eq!(accepted.class_order.len(), 3);
    assert_eq!(accepted.profile.len(), 3);
    // s_used = 3 ≠ 5 ⇒ las ventanas no aplican (contrato §4.4).
    assert!(!accepted.window_t1);
    assert!(!accepted.window_t2);
}
