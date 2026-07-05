//! `leafcert` — certificación exacta por hoja (E4, diseño
//! `132/math/phase-c-design.md` §2.6; contrato paso 3 §4).
//!
//! Pipeline completo por hoja (contrato paso 3 §4): [`solve::solve_leaf`]
//! (Newton multi-arranque + `algnum::guess_minpoly`, guía NO vinculante)
//! propone candidatos; [`verify::verify_leaf`] los verifica EXACTO
//! contra el sistema CM (`Q(α)`) y certifica completitud por
//! eliminación; [`cert::certify_solution`] certifica el embedding
//! (Szöllősi–Östergård, PSD + rango ≤ 2) SIN coordenadas; [`report`]
//! orquesta las tres piezas en un veredicto final por hoja (perfil,
//! Hopf–Pannwitz, ventanas T1/T2) y su persistencia JSON `FEWDLC01`
//! (mismo estilo que los certs de `bnb`/`run`: tmp + rename).
//!
//! Sin flotantes en ningún camino de decisión.

pub mod cert;
pub mod report;
pub mod solve;
pub mod verify;

pub use cert::{certify_embedding, certify_solution, EmbeddingCert};
pub use report::{
    certify_leaf, certify_level, leaf_to_json, write_leaf_cert, write_level_summary, LeafOpts,
    LeafReport, LeafSolution, LeafVerdict, LevelSummary,
};
pub use solve::{solve_leaf, CoordCandidate, LeafCandidate, SolveOpts};
pub use verify::{
    verify_candidate, verify_leaf, DiscardCert, DiscardReason, LeafVerification, VerifiedSolution,
    VerifyOpts, VerifyVerdict,
};
