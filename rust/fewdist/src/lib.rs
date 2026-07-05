//! # fewdist — Fase C de Erdős #132: clasificación exacta de E₁₁(5)
//!
//! Paso 1 del pipeline (diseño: `132/math/phase-c-design.md` §2):
//! capa de enumeración isomorph-free de candidate Gram matrices
//! (= edge-colorings de Kₙ en ≤ s clases de color/distancia, módulo
//! `Sₙ × S_s`), estilo Szöllősi–Östergård, con filtros combinatorios
//! geométricos enchufables.
//!
//! - [`colorgraph`]: representación del coloring (vec lex + máscaras).
//! - [`canon`]: canonicidad lex-min por fuerza bruta (referencia §2.3).
//! - [`orderly`]: orderly generation nivel a nivel (rayon opt-in).
//! - [`filters`]: K₄-free / K₂,₃-free / concíclico (§1.1), enchufables.
//! - [`known`]: colorings de configuraciones realizables conocidas
//!   (E₈(4), E₉(4)) derivados de coordenadas exactas — soundness V2.
//! - [`algnum`]: cuerpos de números reales `Q[t]/(p)` — Sturm, signos
//!   exactos por intervalos aislantes, LLL chico (§2.6, paso 3).
//! - [`elim`]: eliminación por resultantes de sistemas polinomiales
//!   chicos (§2.6-1(iv), paso 3).
//! - [`leafcert`]: certificación exacta por hoja (§2.6, paso 3): solver
//!   de candidatos por Newton multi-arranque + LLL (`leafcert::solve`).
//! - [`extend12`]: descenso n=12 ∧ k=6 (§2.7, paso 3): extensión
//!   coordinate-free de un punto sobre cada `K ∈ E₁₁(5)` en ventana T2,
//!   con `z = |vu|²` cuadrático en la torre `Q(α)(√disc)` y certificado
//!   char-poly de los 12 puntos.
//!
//! Sin flotantes en ningún camino de decisión (regla del workspace).

pub mod algnum;
pub mod bnb;
pub mod canon;
pub mod cm;
pub mod colorgraph;
pub mod dyadic;
pub mod elim;
pub mod extend12;
pub mod filters;
pub mod inherit;
pub mod known;
pub mod leafcert;
pub mod orderly;
pub mod run;
pub mod sha256;

pub use colorgraph::Coloring;
