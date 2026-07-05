//! Representación del edge-coloring de Kₙ.
//!
//! Un coloring es un vector `v` de largo `C(n,2)` sobre colores `0..s`,
//! en el orden de vectorización del diseño §2.1 (S–Ö):
//! `vec G = [G₂₁, G₃₁, G₃₂, G₄₁, …]` — 0-based: pares `(1,0), (2,0),
//! (2,1), (3,0), …`, es decir `v[eidx(i,j)]` con `i > j`.
//! Este orden hace que el prefijo `C(n-1,2)` de un coloring de Kₙ sea
//! exactamente el coloring inducido al borrar el último vértice.

/// Máximo n soportado (máscaras de adyacencia en `u16`).
pub const MAX_N: usize = 16;
/// Máximo número de colores soportado (la Fase C usa s ≤ 6).
pub const MAX_S: usize = 8;

/// Índice de la arista `(i, j)` con `i > j` en el vec.
#[inline]
pub fn eidx(i: usize, j: usize) -> usize {
    debug_assert!(i > j);
    i * (i - 1) / 2 + j
}

/// `C(n,2)`.
#[inline]
pub fn num_edges(n: usize) -> usize {
    n * (n - 1) / 2
}

/// Edge-coloring de Kₙ (no necesariamente canónico).
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Coloring {
    n: usize,
    v: Vec<u8>,
}

impl Coloring {
    /// Construye desde el vec en orden lex.
    ///
    /// # Panics
    /// Si `n < 2`, `n > MAX_N`, el largo no es `C(n,2)` o hay colores
    /// `>= MAX_S`.
    pub fn from_vec(n: usize, v: Vec<u8>) -> Self {
        assert!((2..=MAX_N).contains(&n), "n fuera de rango: {n}");
        assert_eq!(v.len(), num_edges(n), "largo del vec ≠ C(n,2)");
        assert!(v.iter().all(|&c| (c as usize) < MAX_S), "color >= MAX_S");
        Coloring { n, v }
    }

    /// El coloring raíz: K₂ con su única arista de color 0.
    pub fn single_edge() -> Self {
        Coloring { n: 2, v: vec![0] }
    }

    pub fn n(&self) -> usize {
        self.n
    }

    pub fn vec(&self) -> &[u8] {
        &self.v
    }

    /// Color de la arista `{i, j}` (cualquier orden, `i != j`).
    pub fn color(&self, i: usize, j: usize) -> u8 {
        assert_ne!(i, j);
        let (hi, lo) = if i > j { (i, j) } else { (j, i) };
        self.v[eidx(hi, lo)]
    }

    /// Número de colores usados (`max + 1`; los colorings normalizados por
    /// primera aparición usan exactamente `0..num_colors`).
    pub fn num_colors(&self) -> usize {
        self.v.iter().copied().max().unwrap() as usize + 1
    }

    /// Máscaras de adyacencia por vértice y color:
    /// `adj[i][c]` = bitset de vecinos de `i` por aristas de color `c`.
    pub fn adj_masks(&self) -> Vec<[u16; MAX_S]> {
        let mut adj = vec![[0u16; MAX_S]; self.n];
        for i in 1..self.n {
            for j in 0..i {
                let c = self.v[eidx(i, j)] as usize;
                adj[i][c] |= 1 << j;
                adj[j][c] |= 1 << i;
            }
        }
        adj
    }
}
