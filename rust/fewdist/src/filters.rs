//! Filtros combinatorios geométricos enchufables (diseño §1.1 / §2.4).
//!
//! Cada filtro es una condición NECESARIA para que el coloring sea el
//! patrón de distancias de un conjunto de puntos del plano — nunca
//! elimina configuraciones realizables (soundness testeada contra
//! E₈(4) y E₉(4) en `tests/filter_soundness_tests.rs`). Los tres son
//! hereditarios hacia abajo (subconjuntos inducidos), condición para
//! convivir con orderly generation (§2.4).
//!
//! Los filtros ignoran las etiquetas de color (valen para cualquier
//! asignación de distancias a clases), por eso pueden aplicarse durante
//! la enumeración, donde los colores aún no están ordenados por valor.

use crate::colorgraph::{Coloring, MAX_S};

/// Filtro sobre el coloring completo, vía máscaras de adyacencia.
pub trait Filter: Send + Sync {
    fn name(&self) -> &'static str;
    /// `true` si el coloring puede seguir vivo (condición necesaria OK).
    fn passes_masks(&self, n: usize, adj: &[[u16; MAX_S]]) -> bool;
}

/// Aplica un filtro a un coloring (construye las máscaras).
pub fn passes(g: &Coloring, f: &dyn Filter) -> bool {
    f.passes_masks(g.n(), &g.adj_masks())
}

/// ¿Pasa todos los filtros? (máscaras construidas una sola vez).
pub fn passes_all(g: &Coloring, filters: &[Box<dyn Filter>]) -> bool {
    if filters.is_empty() {
        return true;
    }
    let adj = g.adj_masks();
    filters.iter().all(|f| f.passes_masks(g.n(), &adj))
}

/// Los tres filtros geométricos del diseño §1.1, en orden de costo.
pub fn geometric_filters() -> Vec<Box<dyn Filter>> {
    vec![Box::new(K4Free), Box::new(K23Free), Box::new(Concyclic)]
}

/// Ninguna clase de color contiene un K₄: 4 puntos mutuamente
/// equidistantes no existen en R² (el 4º sería el circuncentro del
/// triángulo equilátero, a distancia `s/√3 ≠ s`). Fuente: D9, elemental.
pub struct K4Free;

impl Filter for K4Free {
    fn name(&self) -> &'static str {
        "K4-free"
    }

    fn passes_masks(&self, n: usize, adj: &[[u16; MAX_S]]) -> bool {
        for i in 0..n {
            for (c, &aic) in adj[i].iter().enumerate() {
                // vecinos > i para no repetir tripletas
                let ai = aic & !((1u16 << (i + 1)) - 1);
                let mut m1 = ai;
                while m1 != 0 {
                    let j = m1.trailing_zeros() as usize;
                    m1 &= m1 - 1;
                    let com = ai & adj[j][c];
                    let mut m2 = com;
                    while m2 != 0 {
                        let k = m2.trailing_zeros() as usize;
                        m2 &= m2 - 1;
                        if com & adj[k][c] != 0 {
                            return false; // K4 monocromático
                        }
                    }
                }
            }
        }
        true
    }
}

/// Ninguna clase contiene un K₂,₃: dos puntos tienen ≤ 2 vecinos comunes
/// en una misma clase (dos circunferencias distintas del mismo radio se
/// cortan en ≤ 2 puntos). Fuente: D9, elemental.
pub struct K23Free;

impl Filter for K23Free {
    fn name(&self) -> &'static str {
        "K2,3-free"
    }

    fn passes_masks(&self, n: usize, adj: &[[u16; MAX_S]]) -> bool {
        for i in 1..n {
            for j in 0..i {
                let common_ge3 = adj[i]
                    .iter()
                    .zip(&adj[j])
                    .any(|(&a, &b)| (a & b).count_ones() >= 3);
                if common_ge3 {
                    return false;
                }
            }
        }
        true
    }
}

/// Anti-mellizos: si dos vértices `u, v` tienen la MISMA fila de
/// colores hacia todos los demás (mellizos; el color de `{u,v}` es
/// libre), todo otro punto equidista de `u` y de `v` ⇒ los `n−2`
/// restantes son colineales (bisectriz de `uv`) ⇒ determinan `≥ n−3`
/// distancias distintas (puntos ordenados en la recta: las distancias
/// al primero son crecientes). Si `n−3 > s`, contradicción con las
/// `s` distancias de CUALQUIER hoja: ninguna configuración realizable
/// de la cadena puede contener este subcoloring ⇒ podable (sound).
///
/// OJO: no es monótono hacia arriba como los otros (un hijo puede
/// separar a los mellizos), pero la poda es correcta igual: el prefijo
/// inducido de una hoja realizable nunca tiene mellizos con
/// `n ≥ s+4`, así que ningún ancestro de una hoja realizable se
/// pierde. Mata exactamente las "sombras de coincidencia" (§2.5) que
/// el sistema CM CERRADO no puede refutar (colapsos `y_j = 0` que
/// degeneran a una config plana válida con menos puntos).
pub struct TwinFree {
    /// número de clases de distancia `s` de la corrida
    pub s: usize,
}

impl Filter for TwinFree {
    fn name(&self) -> &'static str {
        "twin-free"
    }

    fn passes_masks(&self, n: usize, adj: &[[u16; MAX_S]]) -> bool {
        if n < self.s + 4 {
            return true; // n−3 ≤ s: sin contradicción
        }
        for u in 1..n {
            for v in 0..u {
                let (bu, bv) = (1u16 << u, 1u16 << v);
                let twins = (0..MAX_S).all(|c| {
                    (adj[u][c] & !bu & !bv) == (adj[v][c] & !bu & !bv)
                });
                if twins {
                    return false;
                }
            }
        }
        true
    }
}

/// Concíclico: para todo `v` y clases `i, j`, la clase `j` induce grado
/// ≤ 2 sobre `N_i(v)`. `N_i(v)` vive en la circunferencia de centro `v`
/// y radio `δᵢ`; una cuerda de longitud fija sale de cada punto de una
/// circunferencia hacia ≤ 2 puntos. Elemental, nuevo respecto de D9.
pub struct Concyclic;

impl Filter for Concyclic {
    fn name(&self) -> &'static str {
        "conciclico"
    }

    fn passes_masks(&self, n: usize, adj: &[[u16; MAX_S]]) -> bool {
        for v in 0..n {
            for &nb in &adj[v] {
                if nb.count_ones() < 3 {
                    continue;
                }
                let mut m = nb;
                while m != 0 {
                    let u = m.trailing_zeros() as usize;
                    m &= m - 1;
                    // grado de u dentro de N_i(v), por cada clase j
                    if adj[u].iter().any(|&au| (au & nb).count_ones() > 2) {
                        return false;
                    }
                }
            }
        }
        true
    }
}
