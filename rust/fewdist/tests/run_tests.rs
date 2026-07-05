//! Tests del pipeline por niveles y la persistencia reanudable (`run`).

use fewdist::bnb::BnbParams;
use fewdist::cm::CmStrength;
use fewdist::run::{advance_level, level_sha256, run_chain, PipelineConfig, RunDir};
use fewdist::Coloring;

fn tmpdir(tag: &str) -> std::path::PathBuf {
    let d = std::env::temp_dir().join(format!(
        "fewdist_run_test_{tag}_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&d);
    d
}

fn cfg_plain(s: usize) -> PipelineConfig {
    PipelineConfig {
        s,
        geometric_filters: false,
        twin_filter: false,
        inheritance: false,
        cm: None,
        cm_strength: CmStrength::Cm4,
    }
}

#[test]
fn advance_level_matches_orderly_counts() {
    // sin filtros/E2/CM el pipeline reproduce S–Ö Table 3 (s=5, n≤5)
    let cfg = cfg_plain(5);
    let mut level = vec![Coloring::single_edge()];
    let expected = [3usize, 24, 956];
    for want in expected {
        let (next, report) = advance_level(&level, &cfg, None);
        assert_eq!(next.len(), want);
        assert_eq!(report.kept, want);
        assert_eq!(report.e1_kept, want);
        assert_eq!(report.e2_killed, 0);
        assert_eq!(report.cm_killed, 0);
        assert_eq!(report.sha256_hex, level_sha256(&next));
        level = next;
    }
}

#[test]
fn full_pipeline_stages_reduce_counts_monotonically() {
    // presupuesto CM mínimo: el test valida la CONSISTENCIA de las
    // etapas (kept = e1 − e2 − cm), no el poder de poda (eso lo miden
    // V3 y el gate R1 en release); con más nodos el suite debug se va
    // a minutos
    let cfg = PipelineConfig {
        s: 5,
        geometric_filters: true,
        twin_filter: true,
        inheritance: true,
        cm: Some(BnbParams {
            max_nodes: 200,
            max_coord_depth: 30,
        }),
        cm_strength: CmStrength::Cm4,
    };
    let mut level = vec![Coloring::single_edge()];
    for _ in 3..=5 {
        let (next, report) = advance_level(&level, &cfg, None);
        assert_eq!(report.kept, report.e1_kept - report.e2_killed - report.cm_killed);
        level = next;
    }
    // la cadena filtrada da 23/916 en n=4/5 ANTES de CM; CM solo puede
    // bajar eso
    assert!(level.len() <= 916);
    assert!(!level.is_empty());
}

#[test]
fn persistence_roundtrip_resume_and_determinism() {
    let dir_path = tmpdir("roundtrip");
    let cfg = cfg_plain(5);

    // corrida hasta n=4
    let dir = RunDir::open(&dir_path, &cfg).unwrap();
    let reports1 = run_chain(&dir, &cfg, 4, false, |_| {}).unwrap();
    assert_eq!(reports1.last().unwrap().kept, 24);

    // reabrir: reanuda desde n=4 y sigue hasta n=5 (solo un nivel nuevo)
    let dir2 = RunDir::open(&dir_path, &cfg).unwrap();
    assert_eq!(dir2.latest_done(10), Some(4));
    let reports2 = run_chain(&dir2, &cfg, 5, false, |_| {}).unwrap();
    assert_eq!(reports2.len(), 1);
    assert_eq!(reports2[0].n, 5);
    assert_eq!(reports2[0].kept, 956);

    // cargar del disco y verificar contra el recomputado
    let loaded = dir2.load_level(5, 5).unwrap().unwrap();
    assert_eq!(loaded.len(), 956);
    assert_eq!(level_sha256(&loaded), reports2[0].sha256_hex);

    // determinismo V9: una corrida fresca da el MISMO hash por nivel
    let dir_path_b = tmpdir("roundtrip_b");
    let dir_b = RunDir::open(&dir_path_b, &cfg).unwrap();
    let reports_b = run_chain(&dir_b, &cfg, 5, false, |_| {}).unwrap();
    let h_b: Vec<&str> = reports_b.iter().map(|r| r.sha256_hex.as_str()).collect();
    let mut h_a: Vec<String> = reports1.iter().map(|r| r.sha256_hex.clone()).collect();
    h_a.push(reports2[0].sha256_hex.clone());
    assert_eq!(h_a, h_b);

    let _ = std::fs::remove_dir_all(&dir_path);
    let _ = std::fs::remove_dir_all(&dir_path_b);
}

#[test]
fn resume_rejects_mismatched_config() {
    let dir_path = tmpdir("cfgmismatch");
    let cfg = cfg_plain(5);
    let dir = RunDir::open(&dir_path, &cfg).unwrap();
    run_chain(&dir, &cfg, 3, false, |_| {}).unwrap();
    drop(dir);
    let other = cfg_plain(4);
    assert!(RunDir::open(&dir_path, &other).is_err());
    let _ = std::fs::remove_dir_all(&dir_path);
}

#[test]
fn incomplete_level_without_marker_is_ignored() {
    let dir_path = tmpdir("nomarker");
    let cfg = cfg_plain(5);
    let dir = RunDir::open(&dir_path, &cfg).unwrap();
    run_chain(&dir, &cfg, 4, false, |_| {}).unwrap();
    // sabotear: borrar el marker de n=4
    std::fs::remove_file(dir_path.join("levels/level_04.done")).unwrap();
    assert_eq!(dir.latest_done(10), Some(3));
    assert!(dir.load_level(5, 4).unwrap().is_none());
    let _ = std::fs::remove_dir_all(&dir_path);
}

#[test]
fn corrupted_payload_is_detected() {
    let dir_path = tmpdir("corrupt");
    let cfg = cfg_plain(5);
    let dir = RunDir::open(&dir_path, &cfg).unwrap();
    run_chain(&dir, &cfg, 4, false, |_| {}).unwrap();
    // flip de un byte del payload
    let bin = dir_path.join("levels/level_04.bin");
    let mut bytes = std::fs::read(&bin).unwrap();
    bytes[20] ^= 1;
    std::fs::write(&bin, &bytes).unwrap();
    assert!(dir.load_level(5, 4).is_err());
    let _ = std::fs::remove_dir_all(&dir_path);
}

#[test]
fn cm_certificates_are_persisted() {
    let dir_path = tmpdir("certs");
    let cfg = PipelineConfig {
        s: 3,
        geometric_filters: true,
        twin_filter: true,
        inheritance: true,
        cm: Some(BnbParams {
            max_nodes: 5_000,
            max_coord_depth: 30,
        }),
        cm_strength: CmStrength::Cm4,
    };
    let dir = RunDir::open(&dir_path, &cfg).unwrap();
    let reports = run_chain(&dir, &cfg, 5, true, |_| {}).unwrap();
    let total_killed: usize = reports.iter().map(|r| r.cm_killed).sum();
    if total_killed > 0 {
        // al menos un archivo de certificados no vacío
        let some_certs = (3..=5).any(|n| {
            let p = dir_path.join(format!("certs/level_{n:02}.cmcert.bin"));
            p.exists() && std::fs::metadata(&p).map(|m| m.len() > 16).unwrap_or(false)
        });
        assert!(some_certs, "cm_killed={total_killed} pero sin certificados en disco");
    }
    let _ = std::fs::remove_dir_all(&dir_path);
}
