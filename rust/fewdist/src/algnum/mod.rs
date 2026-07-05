//! `algnum` — aritmética exacta en cuerpos de números reales `Q[t]/(p)`
//! (diseño `132/math/phase-c-design.md` §2.6; contrato paso 3 §2).
//!
//! Submódulos (se irán agregando en pasos sucesivos):
//!
//! - [`poly`]: polinomio univariado DENSO sobre Z en forma primitiva
//!   ([`IntPoly`]). Todo univariado sobre Q se normaliza a entero
//!   primitivo (los objetos de interés — minpolys, resultantes, secuencias
//!   de Sturm — sólo necesitan raíces y signos, invariantes a la escala).
//! - [`sturm`]: secuencia de Sturm exacta sobre `IntPoly`, conteo de
//!   raíces reales en un intervalo y aislamiento en intervalos diádicos
//!   disjuntos ([`RealRoot`], [`sturm_isolate`]). Define además
//!   `AlgError` (contrato §2.3), reusado por [`field`] (no se redefine).
//! - [`field`]: cuerpo de números `Q[t]/(p)` anclado en una raíz real
//!   (`NumberField`, `AlgNum`): aritmética exacta (suma, resta, producto,
//!   potencias, inverso vía gcd extendido racional). Paso actual: sólo la
//!   aritmética de cuerpo; signo/orden/LLL/torre quedan para pasos
//!   siguientes (contrato §2.3–§2.7, implementados incrementalmente).
//! - [`lll`]: adivinador de minpoly por LLL EXACTO racional
//!   ([`guess_minpoly`]) desde una aproximación diádica de α, con
//!   irreducibilidad PRÁCTICA (raíces racionales + factores de grado bajo,
//!   [`lll::select_factor`]). Guía NO vinculante: todo veredicto se decide
//!   con Sturm/signo. Sin flotantes (diádicos + `BigRational`).
//!
//! Los símbolos públicos se re-exportan PLANOS (`crate::algnum::IntPoly`,
//! …) para que el resto del paso 3 importe siempre por la ruta plana y no
//! dependa de la partición interna en submódulos (contrato §0.5).
//!
//! Sin flotantes en ningún camino de decisión (regla del workspace): la
//! evaluación diádica y racional es EXACTA.

pub mod field;
pub mod lll;
pub mod poly;
pub mod sign;
pub mod sturm;

pub use field::{AlgNum, NumberField};
pub use lll::{guess_minpoly, rational_roots};
pub use poly::IntPoly;
pub use sturm::{sturm_count, sturm_isolate, AlgError, RealRoot};
