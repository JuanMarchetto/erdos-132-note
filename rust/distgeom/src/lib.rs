//! # distgeom — aritmética exacta de distancias para Erdős #132
//!
//! Todo sobre distancias AL CUADRADO, exactas:
//! - [`quadext`]: números `a + b·√d` con `a, b ∈ Q` exactos y `d ∈ Z≥0`.
//! - [`point`]: puntos con coordenadas en `Q(√d)` (dimensión arbitraria).
//! - [`multiset`]: multiset de distancias² y vector de multiplicidades.
//! - [`regular`]: configuraciones exactas de referencia (pentágono regular
//!   vía su matriz de distancias², porque no admite coordenadas planas
//!   en `Q(√5)` — obstrucción por área).
//! - [`circle`]: enumerador (stub) de intersecciones círculo-círculo con
//!   centros y radios² racionales → soluciones en `Q(√Δ)` o certificado
//!   exacto de vacuidad.
//! - [`lattice`]: retícula triangular L△ exacta (normas de Loeschian),
//!   formas canónicas módulo similitud y búsqueda exhaustiva de
//!   n-point k-distance sets (Fase B, n=10 vía Wei 2012).
//!
//! Sin flotantes en ningún camino de decisión.

pub mod circle;
pub mod lattice;
pub mod multiset;
pub mod point;
pub mod quadext;
pub mod regular;
