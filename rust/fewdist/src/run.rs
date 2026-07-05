//! Corrida por niveles persistente y reanudable (diseño §2.9).
//!
//! Pipeline por nivel (orden por costo creciente, diseño §2.2/§2.5):
//!
//! ```text
//! E1 hijos canónicos (filtros §1.1 inline + is_canonical_fast)
//!    └─ E2 herencia (borraduras canonizadas ∈ hash del nivel anterior)
//!        └─ E3 filtro CM (B&B; descarte SOLO con certificado)
//! ```
//!
//! **Determinismo (V9):** cada nivel se recolecta y se ordena lex; el
//! SHA-256 del payload se persiste en el `.bin` y en el `.meta.json`
//! (1 thread ≡ N threads por construcción).
//!
//! **Persistencia:** `<dir>/levels/level_NN.bin` (formato abajo) +
//! `level_NN.meta.json` (humano) + marker `level_NN.done` (atómico:
//! tmp + rename + marker al final). La reanudación toma el mayor nivel
//! con marker, verifica el hash y sigue. Certificados CM opcionales en
//! `<dir>/certs/level_NN.cmcert.bin`.
//!
//! Formato `.bin`: magic `FEWDLV01` (8B) · `s` u8 · `n` u8 · `count`
//! u64 LE · payload (`count · C(n,2)` bytes de vecs canónicos en orden
//! lex) · SHA-256 del payload (32B).

use std::collections::HashSet;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

use crate::bnb::{cm_feasible, BnbParams, Verdict};
use crate::canon::is_canonical_fast;
use crate::cm::{cm_system_with, CmStrength};
use crate::colorgraph::{num_edges, Coloring};
use crate::filters::{geometric_filters, Filter, TwinFree};
use crate::inherit::inheritance_ok;
use crate::orderly::children_with;
use crate::sha256::{hex, Sha256};

#[cfg(feature = "parallel")]
use rayon::prelude::*;

const MAGIC: &[u8; 8] = b"FEWDLV01";

/// Configuración del pipeline (se serializa a `run.json`; una corrida
/// reanudada debe usar la MISMA config).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PipelineConfig {
    pub s: usize,
    /// Filtros K₄/K₂,₃/concíclico inline (§1.1).
    pub geometric_filters: bool,
    /// Filtro anti-mellizos (activo desde n ≥ s+4; mata las sombras de
    /// coincidencia que el CM cerrado no puede refutar).
    pub twin_filter: bool,
    /// Poda E2 por herencia.
    pub inheritance: bool,
    /// Filtro E3 (None = sin CM, p. ej. para regresiones de conteo).
    pub cm: Option<BnbParams>,
    /// Fuerza del sistema CM (CM₄ base; CM₅/CM₆ agregan ecuaciones).
    pub cm_strength: CmStrength,
}

impl PipelineConfig {
    /// Línea JSON canónica de la config (comparación de reanudación).
    pub fn to_json(&self) -> String {
        let cm = match &self.cm {
            None => "null".to_string(),
            Some(p) => format!(
                "{{\"max_nodes\":{},\"max_coord_depth\":{}}}",
                p.max_nodes, p.max_coord_depth
            ),
        };
        format!(
            "{{\"s\":{},\"geometric_filters\":{},\"twin_filter\":{},\"inheritance\":{},\"cm\":{},\"cm_strength\":\"{}\"}}",
            self.s,
            self.geometric_filters,
            self.twin_filter,
            self.inheritance,
            cm,
            self.cm_strength.as_str()
        )
    }
}

/// Reporte por nivel (conteos por etapa + tiempos + hash V9).
#[derive(Debug, Clone)]
pub struct LevelReport {
    pub n: usize,
    /// Hijos canónicos que pasaron filtros geométricos (post E1).
    pub e1_kept: usize,
    /// Podados por herencia E2.
    pub e2_killed: usize,
    /// Descartados por certificado CM (E3).
    pub cm_killed: usize,
    /// Retenidos = tamaño final del nivel.
    pub kept: usize,
    pub sha256_hex: String,
    pub e1_ms: u128,
    pub e2_ms: u128,
    pub cm_ms: u128,
}

/// Hash V9 del nivel: SHA-256 de la concatenación de los vecs (orden
/// lex del nivel).
pub fn level_sha256(level: &[Coloring]) -> String {
    let mut h = Sha256::new();
    for g in level {
        h.update(g.vec());
    }
    hex(&h.finalize())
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

/// Avanza un nivel: padres (nivel `n`) → nivel `n+1` + reporte.
/// Los certificados de descarte CM van a `certs_out` si se pide.
pub fn advance_level(
    parents: &[Coloring],
    cfg: &PipelineConfig,
    mut certs_out: Option<&mut Vec<(Vec<u8>, Vec<u8>)>>,
) -> (Vec<Coloring>, LevelReport) {
    let n = parents.first().map(|g| g.n() + 1).unwrap_or(0);
    let mut filters: Vec<Box<dyn Filter>> = if cfg.geometric_filters {
        geometric_filters()
    } else {
        Vec::new()
    };
    if cfg.twin_filter {
        filters.push(Box::new(TwinFree { s: cfg.s }));
    }

    // E1: hijos canónicos con filtros inline
    let t0 = Instant::now();
    let chunks: Vec<Vec<Coloring>> =
        map_parallel(parents, |p| children_with(p, cfg.s, &filters, &is_canonical_fast));
    let mut level: Vec<Coloring> = chunks.into_iter().flatten().collect();
    level.sort_unstable();
    let e1_kept = level.len();
    let e1_ms = t0.elapsed().as_millis();

    // E2: herencia contra el hash del nivel anterior
    let t1 = Instant::now();
    let mut e2_killed = 0;
    if cfg.inheritance {
        let prev: HashSet<Vec<u8>> = parents.iter().map(|g| g.vec().to_vec()).collect();
        let keep: Vec<bool> = map_parallel(&level, |g| inheritance_ok(g, &prev));
        let mut it = keep.iter();
        level.retain(|_| *it.next().unwrap());
        e2_killed = e1_kept - level.len();
    }
    let e2_ms = t1.elapsed().as_millis();

    // E3: filtro CM (descarte solo con certificado)
    let t2 = Instant::now();
    let mut cm_killed = 0;
    if let Some(params) = &cfg.cm {
        let pre = level.len();
        let verdicts: Vec<Verdict> = map_parallel(&level, |g| {
            cm_feasible(&cm_system_with(g, cfg.cm_strength), params)
        });
        if let Some(out) = certs_out.as_mut() {
            for (g, v) in level.iter().zip(&verdicts) {
                if let Verdict::Infeasible(cert) = v {
                    out.push((g.vec().to_vec(), cert.to_bytes()));
                }
            }
        }
        let mut it = verdicts.iter();
        level.retain(|_| !it.next().unwrap().is_infeasible());
        cm_killed = pre - level.len();
    }
    let cm_ms = t2.elapsed().as_millis();

    let report = LevelReport {
        n,
        e1_kept,
        e2_killed,
        cm_killed,
        kept: level.len(),
        sha256_hex: level_sha256(&level),
        e1_ms,
        e2_ms,
        cm_ms,
    };
    (level, report)
}

// ---------------------------------------------------------------------
// Persistencia
// ---------------------------------------------------------------------

/// Directorio de corrida persistente (`~/erdos/132/fewdist-runs/<id>`).
pub struct RunDir {
    root: PathBuf,
}

impl RunDir {
    /// Abre (o crea) el directorio. Si ya existe `run.json`, la config
    /// debe coincidir EXACTAMENTE (reanudación limpia o error).
    pub fn open(root: impl Into<PathBuf>, cfg: &PipelineConfig) -> io::Result<RunDir> {
        let root = root.into();
        fs::create_dir_all(root.join("levels"))?;
        fs::create_dir_all(root.join("certs"))?;
        let cfg_path = root.join("run.json");
        let line = cfg.to_json();
        if cfg_path.exists() {
            let existing = fs::read_to_string(&cfg_path)?;
            if existing.trim() != line {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!(
                        "config de reanudación no coincide:\n  disco: {}\n  pedida: {}",
                        existing.trim(),
                        line
                    ),
                ));
            }
        } else {
            atomic_write(&cfg_path, format!("{line}\n").as_bytes())?;
        }
        Ok(RunDir { root })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    fn level_bin(&self, n: usize) -> PathBuf {
        self.root.join("levels").join(format!("level_{n:02}.bin"))
    }

    fn level_done(&self, n: usize) -> PathBuf {
        self.root.join("levels").join(format!("level_{n:02}.done"))
    }

    fn level_meta(&self, n: usize) -> PathBuf {
        self.root
            .join("levels")
            .join(format!("level_{n:02}.meta.json"))
    }

    /// Persiste un nivel completo (atómico: tmp + rename + marker).
    pub fn save_level(
        &self,
        s: usize,
        level: &[Coloring],
        report: &LevelReport,
    ) -> io::Result<()> {
        let n = report.n;
        let mut payload = Vec::with_capacity(level.len() * num_edges(n));
        for g in level {
            debug_assert_eq!(g.n(), n);
            payload.extend_from_slice(g.vec());
        }
        let mut hasher = Sha256::new();
        hasher.update(&payload);
        let digest = hasher.finalize();
        debug_assert_eq!(hex(&digest), report.sha256_hex);

        let mut buf = Vec::with_capacity(payload.len() + 64);
        buf.extend_from_slice(MAGIC);
        buf.push(s as u8);
        buf.push(n as u8);
        buf.extend_from_slice(&(level.len() as u64).to_le_bytes());
        buf.extend_from_slice(&payload);
        buf.extend_from_slice(&digest);
        atomic_write(&self.level_bin(n), &buf)?;

        let meta = format!(
            "{{\"n\":{},\"count\":{},\"sha256\":\"{}\",\"e1_kept\":{},\"e2_killed\":{},\"cm_killed\":{},\"e1_ms\":{},\"e2_ms\":{},\"cm_ms\":{}}}\n",
            n, report.kept, report.sha256_hex, report.e1_kept, report.e2_killed,
            report.cm_killed, report.e1_ms, report.e2_ms, report.cm_ms
        );
        atomic_write(&self.level_meta(n), meta.as_bytes())?;
        atomic_write(&self.level_done(n), b"")?;
        Ok(())
    }

    /// Carga un nivel persistido; `None` si no está completo (sin
    /// marker `.done`). Verifica magic, tamaños y SHA-256.
    pub fn load_level(&self, s: usize, n: usize) -> io::Result<Option<Vec<Coloring>>> {
        if !self.level_done(n).exists() {
            return Ok(None);
        }
        let mut buf = Vec::new();
        fs::File::open(self.level_bin(n))?.read_to_end(&mut buf)?;
        let err = |m: &str| io::Error::new(io::ErrorKind::InvalidData, format!("level_{n}: {m}"));
        if buf.len() < 18 + 32 || &buf[..8] != MAGIC {
            return Err(err("header inválido"));
        }
        if buf[8] as usize != s || buf[9] as usize != n {
            return Err(err("s/n no coinciden con la corrida"));
        }
        let count = u64::from_le_bytes(buf[10..18].try_into().unwrap()) as usize;
        let m = num_edges(n);
        let expected = 18 + count * m + 32;
        if buf.len() != expected {
            return Err(err("tamaño inconsistente"));
        }
        let payload = &buf[18..18 + count * m];
        let mut hasher = Sha256::new();
        hasher.update(payload);
        if hasher.finalize()[..] != buf[expected - 32..] {
            return Err(err("SHA-256 no verifica"));
        }
        let mut level = Vec::with_capacity(count);
        for i in 0..count {
            level.push(Coloring::from_vec(n, payload[i * m..(i + 1) * m].to_vec()));
        }
        Ok(Some(level))
    }

    /// Mayor `n` con nivel completo en disco (para reanudar).
    pub fn latest_done(&self, n_max: usize) -> Option<usize> {
        (2..=n_max).rev().find(|&n| self.level_done(n).exists())
    }

    /// Persiste certificados CM de un nivel: secuencia de
    /// `(len_vec u16 · vec · len_cert u32 · cert)`.
    pub fn save_certs(&self, n: usize, certs: &[(Vec<u8>, Vec<u8>)]) -> io::Result<()> {
        let mut buf = Vec::new();
        buf.extend_from_slice(b"FEWDCMC1");
        buf.extend_from_slice(&(certs.len() as u64).to_le_bytes());
        for (vec, cert) in certs {
            buf.extend_from_slice(&(vec.len() as u16).to_le_bytes());
            buf.extend_from_slice(vec);
            buf.extend_from_slice(&(cert.len() as u32).to_le_bytes());
            buf.extend_from_slice(cert);
        }
        atomic_write(
            &self.root.join("certs").join(format!("level_{n:02}.cmcert.bin")),
            &buf,
        )
    }

    /// Escribe una línea de estado (marker de progreso para corridas
    /// largas monitoreables desde afuera).
    pub fn write_state(&self, state: &str) -> io::Result<()> {
        atomic_write(&self.root.join("STATE"), format!("{state}\n").as_bytes())
    }
}

/// Nivel persistido leído standalone (contrato paso 3 §1.2): mismo
/// formato/validación que [`RunDir::load_level`] (magic, tamaños,
/// SHA-256), pero sin requerir una `PipelineConfig` de corrida — `s` se
/// lee del propio archivo. El **índice lex 0-based** dentro de
/// `colorings` es la identidad estable de cada hoja para el paso 3
/// (`leafcert`, `e11_leafcert`).
pub struct LevelFile {
    pub s: usize,
    pub n: usize,
    pub sha256_hex: String,
    pub colorings: Vec<Coloring>,
}

/// Lee y valida un `level_NN.bin` sin necesidad de abrir una [`RunDir`]
/// (misma validación que `load_level`: magic, tamaños, SHA-256).
pub fn read_level_bin(path: &Path) -> io::Result<LevelFile> {
    let mut buf = Vec::new();
    fs::File::open(path)?.read_to_end(&mut buf)?;
    let err = |m: &str| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("{}: {m}", path.display()),
        )
    };
    if buf.len() < 18 + 32 || &buf[..8] != MAGIC {
        return Err(err("header inválido"));
    }
    let s = buf[8] as usize;
    let n = buf[9] as usize;
    let count = u64::from_le_bytes(buf[10..18].try_into().unwrap()) as usize;
    let m = num_edges(n);
    let expected = 18 + count * m + 32;
    if buf.len() != expected {
        return Err(err("tamaño inconsistente"));
    }
    let payload = &buf[18..18 + count * m];
    let mut hasher = Sha256::new();
    hasher.update(payload);
    let digest = hasher.finalize();
    if digest[..] != buf[expected - 32..] {
        return Err(err("SHA-256 no verifica"));
    }
    let mut colorings = Vec::with_capacity(count);
    for i in 0..count {
        colorings.push(Coloring::from_vec(n, payload[i * m..(i + 1) * m].to_vec()));
    }
    Ok(LevelFile {
        s,
        n,
        sha256_hex: hex(&digest),
        colorings,
    })
}

/// Escritura atómica: tmp en el mismo directorio + `sync_all` + rename.
/// `pub(crate)` (contrato paso 3 §0): reusada por `leafcert::cert` para
/// persistir certificados por hoja con el mismo patrón tmp+rename.
pub(crate) fn atomic_write(path: &Path, data: &[u8]) -> io::Result<()> {
    let tmp = path.with_extension("tmp");
    {
        let mut f = fs::File::create(&tmp)?;
        f.write_all(data)?;
        f.sync_all()?;
    }
    fs::rename(&tmp, path)
}

/// Corre (o reanuda) la cadena hasta `n_max`; devuelve el reporte de
/// cada nivel calculado en esta invocación. `save_certs`: persistir los
/// certificados CM por nivel.
pub fn run_chain(
    dir: &RunDir,
    cfg: &PipelineConfig,
    n_max: usize,
    save_certs: bool,
    mut on_level: impl FnMut(&LevelReport),
) -> io::Result<Vec<LevelReport>> {
    let mut reports = Vec::new();
    let (mut n, mut level) = match dir.latest_done(n_max) {
        Some(n) => (
            n,
            dir.load_level(cfg.s, n)?
                .expect("latest_done garantiza .done"),
        ),
        None => {
            let root = vec![Coloring::single_edge()];
            let report = LevelReport {
                n: 2,
                e1_kept: 1,
                e2_killed: 0,
                cm_killed: 0,
                kept: 1,
                sha256_hex: level_sha256(&root),
                e1_ms: 0,
                e2_ms: 0,
                cm_ms: 0,
            };
            dir.save_level(cfg.s, &root, &report)?;
            (2, root)
        }
    };
    while n < n_max {
        dir.write_state(&format!("computing level {} from {} parents", n + 1, level.len()))?;
        let mut certs = Vec::new();
        let (next, mut report) = advance_level(
            &level,
            cfg,
            if save_certs { Some(&mut certs) } else { None },
        );
        // robusto ante niveles vacíos (parents = [] no sabe su n)
        report.n = n + 1;
        if save_certs {
            dir.save_certs(report.n, &certs)?;
        }
        dir.save_level(cfg.s, &next, &report)?;
        on_level(&report);
        reports.push(report);
        level = next;
        n += 1;
    }
    dir.write_state(&format!("done up to level {n}"))?;
    Ok(reports)
}
