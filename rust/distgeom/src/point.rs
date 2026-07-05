//! Puntos con coordenadas exactas en `Q(√d)`, dimensión arbitraria.

use crate::quadext::QuadExt;

/// Punto con coordenadas en `Q(√d)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Point {
    coords: Vec<QuadExt>,
}

impl Point {
    /// # Panics
    /// Si no hay coordenadas.
    pub fn new(coords: Vec<QuadExt>) -> Self {
        assert!(
            !coords.is_empty(),
            "un punto necesita al menos una coordenada"
        );
        Point { coords }
    }

    pub fn dim(&self) -> usize {
        self.coords.len()
    }

    /// Distancia al cuadrado, exacta.
    ///
    /// # Panics
    /// Si las dimensiones no coinciden o los radicandos son incompatibles.
    pub fn sqdist(&self, other: &Point) -> QuadExt {
        assert_eq!(self.dim(), other.dim(), "dimensiones distintas");
        self.coords
            .iter()
            .zip(&other.coords)
            .map(|(x, y)| {
                let diff = x.clone() - y.clone();
                diff.clone() * diff
            })
            .fold(QuadExt::from_ratio(0, 1), |acc, t| acc + t)
    }
}
