//! # PROVISIONAL — capa g(n)
//!
//! La semántica exacta de g(n) (orden de cuantificadores sobre A, el
//! intervalo I, y si A es conjunto o multiconjunto) está siendo verificada
//! por otro agente. NO usar este módulo para afirmar valores de g(n)
//! hasta que `/home/marche/erdos/708/math/definition.md` esté cerrado.
//!
//! Lo único que se expone acá es una agregación inequívoca del problema
//! interno: "peor min|B| sobre una familia de offsets, con A fijo". Eso es
//! una cota inferior de cualquier variante razonable de g(|A|) que
//! cuantifique universalmente sobre intervalos, pero la correspondencia
//! precisa con g(n) queda pendiente de definition.md.

use crate::instance::Instance;
use crate::solver::min_cover;

/// Máximo de `min|B|` sobre los offsets dados, con `A` fijo.
///
/// Devuelve `None` si ALGÚN offset es infactible (en ese caso la
/// agregación no está bien definida como cota; se propaga la señal).
pub fn worst_min_cover_over_offsets(a: &[u64], offsets: Vec<u128>) -> Option<usize> {
    let mut worst = 0usize;
    for start in offsets {
        let inst = Instance::new(a.to_vec(), start);
        match min_cover(&inst) {
            Some(cover) => worst = worst.max(cover.elements.len()),
            None => return None,
        }
    }
    Some(worst)
}
