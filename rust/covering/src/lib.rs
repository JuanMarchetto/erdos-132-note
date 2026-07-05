//! # covering — harness exacto para el problema interno de Erdős #708
//!
//! Problema interno (inequívoco): dado un multiconjunto `A` de enteros `>= 2`
//! y un intervalo `I` de `max(A)` enteros consecutivos, hallar el mínimo
//! `|B|` con `B ⊆ I` tal que `prod(A) | prod(B)`.
//!
//! La capa `g(n)` (cuantificación sobre `A` e `I`) vive en [`provisional`]
//! y está marcada PROVISIONAL hasta que se cierre la verificación de la
//! semántica exacta (ver `/home/marche/erdos/708/math/definition.md`).
//!
//! Todo es aritmética entera exacta (`u128`); no hay flotantes ni
//! aleatoriedad en el camino de decisión.

pub mod hunt;
pub mod instance;
pub mod provisional;
pub mod solver;
pub mod valuation;
