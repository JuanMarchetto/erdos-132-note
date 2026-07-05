//! Orquestación del pipeline por hoja (diseño `phase-c-design.md` §2.6
//! completo; contrato paso 3 §4.1-7, §4.2, §4.5, §4.6, §4.7). Combina
//! [`super::solve::solve_leaf`] (candidatos, guía NO vinculante),
//! [`super::verify::verify_leaf`] (verificación EXACTA + completitud por
//! eliminación) y [`super::cert::certify_solution`] (certificado de
//! embedding Szöllősi–Östergård SIN coordenadas) en un solo veredicto
//! final por hoja, con el perfil de distancias (clase diámetro,
//! Hopf–Pannwitz, ventanas T1/T2) y la persistencia JSON `FEWDLC01`
//! (mismo estilo tmp+rename que los certs de `bnb`/`run`).
//!
//! Sin flotantes en ningún camino de decisión: todo sale de
//! `VerifiedSolution`/`EmbeddingCert` (aritmética exacta de `Q(α)`).

#![allow(dead_code)]

use std::io;
use std::path::{Path, PathBuf};

use crate::colorgraph::Coloring;
use crate::run;
use crate::sha256::sha256_hex;

use crate::algnum::{AlgNum, IntPoly};
use crate::dyadic::{Dyadic, DyInterval};

use super::cert::{certify_solution, EmbeddingCert};
use super::solve::{solve_leaf, SolveOpts};
use super::verify::{
    verify_leaf, DiscardCert, DiscardReason, VerifiedSolution, VerifyOpts, VerifyVerdict,
};

#[cfg(feature = "parallel")]
use rayon::prelude::*;

/// Veredicto final de la hoja (contrato §4.2/§4.3): combina la
/// verificación exacta ([`VerifiedSolution::accepted`]) CON el
/// certificado de embedding ([`EmbeddingCert::realizable`]) — una
/// solución de `verify_leaf` puede satisfacer las `eqs`/positividad/
/// distinción y aun así fallar PSD o rango (embedding en el plano).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeafVerdict {
    Realizable,
    Infeasible,
    Undecided,
}

/// Opciones del pipeline completo de la hoja: agrupa las de cada etapa
/// + el rango objetivo del embedding (`2` = plano, diseño §2.6-6).
#[derive(Debug, Clone)]
pub struct LeafOpts {
    pub solve: SolveOpts,
    pub verify: VerifyOpts,
    pub target_rank: usize,
}

impl Default for LeafOpts {
    fn default() -> Self {
        LeafOpts {
            solve: SolveOpts::default(),
            verify: VerifyOpts::default(),
            target_rank: 2,
        }
    }
}

/// Solución exacta de la hoja + su certificado de embedding + el perfil
/// de distancias (contrato §4.1-7, §4.5).
#[derive(Debug, Clone)]
pub struct LeafSolution {
    pub verified: VerifiedSolution,
    pub embed: EmbeddingCert,
    /// Colores ordenados por `y` DECRECIENTE (empate imposible: `distinct`).
    pub class_order: Vec<u8>,
    /// Multiplicidad en `g` de `class_order[t]`; `[0]` = clase diámetro.
    pub profile: Vec<usize>,
    /// Hopf–Pannwitz: `profile[0] <= n`.
    pub hopf_ok: bool,
    pub window_t1: bool,
    pub window_t2: bool,
    /// = `verified.accepted && embed.realizable`.
    pub accepted: bool,
}

/// Reporte completo de la hoja (contrato §4.2, tipo `LeafReport`).
#[derive(Debug, Clone)]
pub struct LeafReport {
    pub index: usize,
    pub coloring: Coloring,
    pub verdict: LeafVerdict,
    pub complete: bool,
    pub solutions: Vec<LeafSolution>,
    pub discards: Vec<DiscardCert>,
}

/// Colores ordenados por `y` DECRECIENTE (`class_order`, contrato §4.1-7:
/// empate imposible por `distinct`) + multiplicidad en `g` de cada uno
/// (`profile[t]` = multiplicidad de `class_order[t]`; `[0]` = diámetro).
fn class_order_and_profile(sol: &VerifiedSolution, g: &Coloring) -> (Vec<u8>, Vec<usize>) {
    let num_colors = sol.y.len();
    let mut order: Vec<u8> = (0..num_colors as u8).collect();
    order.sort_by(|&a, &b| sol.field.cmp(&sol.y[b as usize], &sol.y[a as usize]));
    let mut counts = vec![0usize; num_colors];
    for &c in g.vec() {
        counts[c as usize] += 1;
    }
    let profile = order.iter().map(|&c| counts[c as usize]).collect();
    (order, profile)
}

/// Ventanas T1/T2 de perfil (contrato §4.5): sólo definidas con
/// `s_used = 5` (contrato §4.4: otro `s_used` ⇒ ambas `false`).
fn window_membership(profile: &[usize]) -> (bool, bool) {
    if profile.len() != 5 {
        return (false, false);
    }
    let t1 = (2..=7).contains(&profile[0]) && profile[1..].iter().all(|&p| p >= 12);
    let t2 = profile.iter().all(|&p| (3..=13).contains(&p)) && profile[0] <= 11;
    (t1, t2)
}

/// Cuenta de descartes por sombra (`DiscardReason::Shadow`) de la hoja.
fn shadow_count(r: &LeafReport) -> usize {
    r.discards
        .iter()
        .filter(|d| matches!(d.reason, DiscardReason::Shadow { .. }))
        .count()
}

/// Punto de entrada del pipeline completo por hoja (contrato §4.1
/// pasos 1-7): solve → verify (eqs/completitud/positividad/distinción)
/// → cert (embedding) → perfil/ventanas → veredicto final.
///
/// `accepted` de cada [`LeafSolution`] exige TAMBIÉN el embedding
/// (`eqs_ok ∧ positive ∧ distinct` de `verify` NO alcanza: una solución
/// algebraica del sistema CM puede fallar PSD/rango ≤ 2). El veredicto
/// final es conservador (contrato: "nunca se adivina"): si `verify_leaf`
/// reporta `Realizable` (porque encontró una solución algebraica válida,
/// vía candidato o vía la completitud independiente por eliminación) pero
/// NINGUNA de nuestras [`LeafSolution`] con coordenadas pasa el embedding,
/// NO se declara `Infeasible` (podría existir una solución real cuyo
/// embedding no llegamos a construir) — se reporta `Undecided`.
pub fn certify_leaf(g: &Coloring, index: usize, opts: &LeafOpts) -> LeafReport {
    let cands = solve_leaf(g, &opts.solve);
    let verification = verify_leaf(g, &cands, &opts.verify);

    let solutions: Vec<LeafSolution> = verification
        .solutions
        .into_iter()
        .map(|sol| {
            let embed = certify_solution(g, &sol, opts.target_rank);
            let (class_order, profile) = class_order_and_profile(&sol, g);
            let hopf_ok = profile.first().is_some_and(|&d| d <= g.n());
            let (window_t1, window_t2) = window_membership(&profile);
            let accepted = sol.accepted && embed.realizable;
            LeafSolution {
                verified: sol,
                embed,
                class_order,
                profile,
                hopf_ok,
                window_t1,
                window_t2,
                accepted,
            }
        })
        .collect();

    let any_accepted = solutions.iter().any(|s| s.accepted);
    let verdict = if any_accepted {
        LeafVerdict::Realizable
    } else {
        match verification.verdict {
            VerifyVerdict::Realizable => LeafVerdict::Undecided,
            VerifyVerdict::Infeasible => LeafVerdict::Infeasible,
            VerifyVerdict::Undecided => LeafVerdict::Undecided,
        }
    };

    LeafReport {
        index,
        coloring: g.clone(),
        verdict,
        complete: verification.complete,
        solutions,
        discards: verification.discards,
    }
}

// ─────────────────────────── codificación JSON ─────────────────────────
//
// Sin serde (estilo `run.rs`): BigInt = string decimal; BigRational =
// "p/q" (ya reducido, denominador > 0 por invariante de `AlgNum`); Dyadic
// = {"m":<BigInt>,"e":<i64>}; DyInterval = {"lo":Dyadic,"hi":Dyadic};
// IntPoly = array ASCENDENTE de strings; AlgNum = array ASCENDENTE de
// racionales (contrato §4.6).

fn intpoly_json(p: &IntPoly) -> String {
    let items: Vec<String> = p.coeffs.iter().map(|c| format!("\"{c}\"")).collect();
    format!("[{}]", items.join(","))
}

fn algnum_json(a: &AlgNum) -> String {
    let items: Vec<String> = a
        .coeffs
        .iter()
        .map(|c| format!("\"{}/{}\"", c.numer(), c.denom()))
        .collect();
    format!("[{}]", items.join(","))
}

fn dyadic_json(d: &Dyadic) -> String {
    format!("{{\"m\":\"{}\",\"e\":{}}}", d.mantissa(), d.exp())
}

fn dyinterval_json(iv: &DyInterval) -> String {
    format!("{{\"lo\":{},\"hi\":{}}}", dyadic_json(iv.lo()), dyadic_json(iv.hi()))
}

fn u8_array_json(xs: &[u8]) -> String {
    let items: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", items.join(","))
}

fn usize_array_json(xs: &[usize]) -> String {
    let items: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", items.join(","))
}

fn discard_reason_json(reason: &DiscardReason) -> String {
    match reason {
        DiscardReason::NonPositive { color, sign } => {
            format!("{{\"kind\":\"non_positive\",\"color\":{color},\"sign\":{sign}}}")
        }
        DiscardReason::Shadow { color_a, color_b } => {
            format!("{{\"kind\":\"shadow\",\"color_a\":{color_a},\"color_b\":{color_b}}}")
        }
        DiscardReason::EqsFail => "{\"kind\":\"eqs_fail\"}".to_string(),
        DiscardReason::Undetermined => "{\"kind\":\"undetermined\"}".to_string(),
    }
}

fn discard_cert_json(d: &DiscardCert) -> String {
    format!(
        "{{\"reason\":{},\"gen_minpoly\":{}}}",
        discard_reason_json(&d.reason),
        intpoly_json(&d.gen_minpoly)
    )
}

fn verdict_str(v: LeafVerdict) -> &'static str {
    match v {
        LeafVerdict::Realizable => "realizable",
        LeafVerdict::Infeasible => "infeasible",
        LeafVerdict::Undecided => "undecided",
    }
}

fn solution_json(sol: &LeafSolution) -> String {
    let y_items: Vec<String> = sol.verified.y.iter().map(algnum_json).collect();
    let charpoly_items: Vec<String> = sol.embed.charpoly.iter().map(algnum_json).collect();
    format!(
        "{{\"minpoly\":{},\"alpha\":{},\"y\":[{}],\"charpoly\":[{}],\
         \"psd\":{},\"rank_le\":{},\"positive\":{},\"distinct\":{},\
         \"eqs_ok\":{},\"accepted\":{},\"class_order\":{},\"profile\":{},\
         \"hopf_ok\":{},\"window_t1\":{},\"window_t2\":{}}}",
        intpoly_json(sol.verified.field.minpoly()),
        dyinterval_json(&sol.verified.field.root_interval()),
        y_items.join(","),
        charpoly_items.join(","),
        sol.embed.psd,
        sol.embed.rank_le,
        sol.verified.positive,
        sol.verified.distinct,
        sol.verified.eqs_ok,
        sol.accepted,
        u8_array_json(&sol.class_order),
        usize_array_json(&sol.profile),
        sol.hopf_ok,
        sol.window_t1,
        sol.window_t2,
    )
}

/// Codifica el reporte de la hoja al JSON `FEWDLC01` (contrato §4.6);
/// `level_s` = target de colores de la corrida (`LevelFile::s`),
/// `level_sha` = SHA-256 hex del nivel completo (§1.2, `LevelFile::sha256_hex`).
pub fn leaf_to_json(r: &LeafReport, level_s: usize, level_n: usize, level_sha: &str) -> String {
    let coloring_sha = sha256_hex(r.coloring.vec());
    let coloring_arr: Vec<String> = r.coloring.vec().iter().map(|c| c.to_string()).collect();
    let solutions_arr: Vec<String> = r.solutions.iter().map(solution_json).collect();
    let discards_arr: Vec<String> = r.discards.iter().map(discard_cert_json).collect();
    format!(
        "{{\"format\":\"FEWDLC01\",\"s\":{},\"n\":{},\"index\":{},\
         \"coloring\":[{}],\"coloring_sha256\":\"{}\",\"level_sha256\":\"{}\",\
         \"verdict\":\"{}\",\"complete\":{},\"num_colors\":{},\"shadow_count\":{},\
         \"solutions\":[{}],\"discards\":[{}]}}",
        level_s,
        level_n,
        r.index,
        coloring_arr.join(","),
        coloring_sha,
        level_sha,
        verdict_str(r.verdict),
        r.complete,
        r.coloring.num_colors(),
        shadow_count(r),
        solutions_arr.join(","),
        discards_arr.join(","),
    )
}

/// Nombre de archivo determinista de la hoja (contrato §4.7):
/// `leaf_{index:05}_{hash8}.json`, `hash8` = 8 primeros hex del SHA-256
/// del vec de la hoja.
fn leaf_file_name(index: usize, coloring_sha256: &str) -> String {
    format!("leaf_{index:05}_{}.json", &coloring_sha256[..8])
}

/// Directorio de certificados de un nivel: `<root>/leafcerts/level_NN/`.
fn level_cert_dir(root: &Path, level_n: usize) -> PathBuf {
    root.join("leafcerts").join(format!("level_{level_n:02}"))
}

/// Persiste el certificado de una hoja (escritura atómica vía
/// `run::atomic_write`, contrato §4.7). Devuelve la ruta escrita.
pub fn write_leaf_cert(
    root: &Path,
    level_s: usize,
    level_n: usize,
    level_sha: &str,
    r: &LeafReport,
) -> io::Result<PathBuf> {
    let dir = level_cert_dir(root, level_n);
    std::fs::create_dir_all(&dir)?;
    let coloring_sha = sha256_hex(r.coloring.vec());
    let path = dir.join(leaf_file_name(r.index, &coloring_sha));
    let json = leaf_to_json(r, level_s, level_n, level_sha);
    run::atomic_write(&path, format!("{json}\n").as_bytes())?;
    Ok(path)
}

/// Busca `"key":"..."` (valor string) en un JSON de una línea escrito
/// por [`leaf_to_json`]; `None` si la clave no aparece.
fn json_field_str(text: &str, key: &str) -> Option<String> {
    let pat = format!("\"{key}\":\"");
    let start = text.find(&pat)? + pat.len();
    let rest = &text[start..];
    let end = rest.find('"')?;
    Some(rest[..end].to_string())
}

/// Busca `"key":<dígitos>` (valor numérico sin comillas) en el mismo
/// formato.
fn json_field_num(text: &str, key: &str) -> Option<u64> {
    let pat = format!("\"{key}\":");
    let start = text.find(&pat)? + pat.len();
    let rest = &text[start..];
    let end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    if end == 0 {
        return None;
    }
    rest[..end].parse().ok()
}

/// Si ya existe un certificado válido para esta hoja (mismo formato +
/// mismo `coloring_sha256`), reanuda: devuelve `(verdict, shadow_count)`
/// leídos del JSON persistido sin recomputar nada (contrato §4.7:
/// "existencia + formato válido + sha match ⇒ hoja hecha"). Cualquier
/// discrepancia (archivo ausente, corrupto, formato distinto, sha que no
/// coincide) ⇒ `None`: la hoja se recomputa (nunca se confía a medias).
fn load_cached(path: &Path, expected_sha: &str) -> Option<(LeafVerdict, usize)> {
    let text = std::fs::read_to_string(path).ok()?;
    if json_field_str(&text, "format")?.as_str() != "FEWDLC01" {
        return None;
    }
    if json_field_str(&text, "coloring_sha256")?.as_str() != expected_sha {
        return None;
    }
    let verdict = match json_field_str(&text, "verdict")?.as_str() {
        "realizable" => LeafVerdict::Realizable,
        "infeasible" => LeafVerdict::Infeasible,
        "undecided" => LeafVerdict::Undecided,
        _ => return None,
    };
    let shadows = json_field_num(&text, "shadow_count")? as usize;
    Some((verdict, shadows))
}

/// Conteos + metadata del nivel completo (summary JSON de `e11_leafcert`).
#[derive(Debug, Clone)]
pub struct LevelSummary {
    pub level_n: usize,
    pub level_sha256: String,
    pub total: usize,
    pub realizable: usize,
    pub infeasible: usize,
    pub undecided: usize,
    pub shadows: usize,
    pub resumed: usize,
    pub computed: usize,
}

impl LevelSummary {
    pub fn to_json(&self) -> String {
        format!(
            "{{\"level_n\":{},\"level_sha256\":\"{}\",\"total\":{},\
             \"realizable\":{},\"infeasible\":{},\"undecided\":{},\
             \"shadows\":{},\"resumed\":{},\"computed\":{}}}",
            self.level_n,
            self.level_sha256,
            self.total,
            self.realizable,
            self.infeasible,
            self.undecided,
            self.shadows,
            self.resumed,
            self.computed,
        )
    }
}

fn level_summary_path(root: &Path, level_n: usize) -> PathBuf {
    root.join("leafcerts")
        .join(format!("level_{level_n:02}.summary.json"))
}

/// Persiste el summary del nivel (escritura atómica, contrato §4.7:
/// `<dir>/leafcerts/level_NN.summary.json`). Llamada automáticamente al
/// final de [`certify_level`]; pública para reconstruirlo aparte si hace
/// falta (p. ej. tras una corrida interrumpida a medias).
pub fn write_level_summary(root: &Path, summary: &LevelSummary) -> io::Result<PathBuf> {
    let path = level_summary_path(root, summary.level_n);
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)?;
    }
    run::atomic_write(&path, format!("{}\n", summary.to_json()).as_bytes())?;
    Ok(path)
}

fn map_parallel<T, U, F>(items: &[T], f: F) -> Vec<U>
where
    T: Sync,
    U: Send,
    F: Fn(&T) -> U + Sync + Send,
{
    #[cfg(feature = "parallel")]
    {
        items.par_iter().map(f).collect()
    }
    #[cfg(not(feature = "parallel"))]
    {
        items.iter().map(f).collect()
    }
}

/// Procesa TODAS las hojas de un nivel (reanudable: hojas ya
/// certificadas se saltean; nunca se adivina un veredicto). Paraleliza
/// por hoja bajo la feature `parallel` (rayon; respeta el pool global
/// configurado por el bin — `nice -n 19`, ≤ 12 threads).
pub fn certify_level(
    root: &Path,
    lf: &run::LevelFile,
    opts: &LeafOpts,
) -> io::Result<LevelSummary> {
    let dir = level_cert_dir(root, lf.n);
    std::fs::create_dir_all(&dir)?;

    let mut resumed = 0usize;
    let mut realizable = 0usize;
    let mut infeasible = 0usize;
    let mut undecided = 0usize;
    let mut shadows = 0usize;
    let mut pending: Vec<usize> = Vec::new();

    for (index, g) in lf.colorings.iter().enumerate() {
        let coloring_sha = sha256_hex(g.vec());
        let path = dir.join(leaf_file_name(index, &coloring_sha));
        match load_cached(&path, &coloring_sha) {
            Some((verdict, sc)) => {
                resumed += 1;
                shadows += sc;
                match verdict {
                    LeafVerdict::Realizable => realizable += 1,
                    LeafVerdict::Infeasible => infeasible += 1,
                    LeafVerdict::Undecided => undecided += 1,
                }
            }
            None => pending.push(index),
        }
    }

    let compute_one = |&index: &usize| -> io::Result<(LeafVerdict, usize)> {
        let g = &lf.colorings[index];
        let report = certify_leaf(g, index, opts);
        let verdict = report.verdict;
        let sc = shadow_count(&report);
        write_leaf_cert(root, lf.s, lf.n, &lf.sha256_hex, &report)?;
        Ok((verdict, sc))
    };

    let computed = pending.len();
    let results: Vec<io::Result<(LeafVerdict, usize)>> = map_parallel(&pending, compute_one);
    for r in results {
        let (verdict, sc) = r?;
        shadows += sc;
        match verdict {
            LeafVerdict::Realizable => realizable += 1,
            LeafVerdict::Infeasible => infeasible += 1,
            LeafVerdict::Undecided => undecided += 1,
        }
    }

    let summary = LevelSummary {
        level_n: lf.n,
        level_sha256: lf.sha256_hex.clone(),
        total: lf.colorings.len(),
        realizable,
        infeasible,
        undecided,
        shadows,
        resumed,
        computed,
    };
    write_level_summary(root, &summary)?;
    Ok(summary)
}

#[cfg(test)]
mod tests {
    use super::window_membership;

    // Clasificador T1/T2 (contrato §4.5) con perfil de LARGO 5 (el único
    // largo donde las fórmulas se evalúan; otro largo ⇒ early-return
    // `(false, false)`). Estos tests ejercitan la lógica REAL de los
    // predicados y clavan los bordes de los rangos `2..=7` / `3..=13` /
    // `profile[0] ≤ 11` para que un corrimiento pase con test rojo.

    /// Otro largo ⇒ ambas falsas (contrato §4.4: ventanas sólo con
    /// `s_used = 5`).
    #[test]
    fn largo_distinto_de_5_ambas_falsas() {
        assert_eq!(window_membership(&[4, 12, 12]), (false, false));
        assert_eq!(window_membership(&[]), (false, false));
        assert_eq!(window_membership(&[4, 12, 12, 12, 13, 12]), (false, false));
    }

    /// T1 puro (no T2): `profile[0] ∈ 2..=7` ∧ resto `≥ 12`, con un valor
    /// `> 13` que rompe T2.
    #[test]
    fn t1_puro() {
        let (t1, t2) = window_membership(&[3, 12, 14, 14, 12]);
        assert!(t1, "profile[0]=3∈2..7 y resto≥12 ⇒ T1");
        assert!(!t2, "14 > 13 ⇒ fuera de T2");
    }

    /// T2 puro (no T1): todo en `3..=13`, `profile[0] ≤ 11`, con
    /// `profile[0] = 10 ∉ 2..=7` y un `profile[i] < 12` que rompen T1.
    #[test]
    fn t2_puro() {
        let (t1, t2) = window_membership(&[10, 11, 12, 11, 11]);
        assert!(!t1, "profile[0]=10 ∉ 2..=7 ⇒ no T1");
        assert!(t2, "todo en 3..=13 y profile[0]=10≤11 ⇒ T2");
    }

    /// Solape T1 ∩ T2: `[4,12,12,12,13]` cae en ambas ventanas.
    #[test]
    fn solape_t1_t2() {
        assert_eq!(window_membership(&[4, 12, 12, 12, 13]), (true, true));
    }

    /// Bordes de `profile[0] ∈ 2..=7` (T1): 2 y 7 dentro, 1 y 8 fuera.
    #[test]
    fn borde_diametro_t1() {
        assert!(window_membership(&[2, 12, 12, 12, 12]).0, "2 dentro");
        assert!(window_membership(&[7, 12, 12, 12, 12]).0, "7 dentro");
        assert!(!window_membership(&[1, 12, 12, 12, 12]).0, "1 fuera");
        assert!(!window_membership(&[8, 12, 12, 12, 12]).0, "8 fuera");
    }

    /// Borde `profile[i] ≥ 12` (T1, i ≥ 1): 12 pasa, 11 no.
    #[test]
    fn borde_riqueza_t1() {
        assert!(window_membership(&[4, 12, 12, 12, 12]).0, "12 ≥ 12");
        assert!(!window_membership(&[4, 12, 12, 12, 11]).0, "11 < 12 rompe T1");
    }

    /// Bordes de `3..=13` (T2): 3 y 13 dentro; 2 (bajo) y 14 (alto) fuera.
    #[test]
    fn bordes_rango_t2() {
        assert!(window_membership(&[3, 3, 13, 3, 3]).1, "3 y 13 dentro");
        assert!(!window_membership(&[3, 2, 13, 3, 3]).1, "2 < 3 rompe T2");
        assert!(!window_membership(&[3, 14, 13, 3, 3]).1, "14 > 13 rompe T2");
    }

    /// Borde `profile[0] ≤ 11` (T2): 11 dentro, 12 fuera (con el resto
    /// dentro de `3..=13`).
    #[test]
    fn borde_diametro_t2() {
        assert!(window_membership(&[11, 13, 13, 13, 5]).1, "profile[0]=11 ≤ 11");
        assert!(
            !window_membership(&[12, 13, 13, 13, 4]).1,
            "profile[0]=12 > 11 rompe T2"
        );
    }
}
