//! Polinomios de Cayley–Menger por coloring (diseño §2.5, módulo `cm`).
//!
//! Variables `y_0..y_{s−1}` = distancias² de las clases de color
//! (incógnitas). Para un candidato `g`:
//!
//! - cada 3-subconjunto `T` da `CM₃(T)(y) ≥ 0` — la forma de Herón
//!   `16·área² = 2(ab+bc+ca) − a² − b² − c²`, homogénea cuadrática;
//! - cada 4-subconjunto `Q` da `CM₄(Q)(y) = 0` — el determinante de
//!   Cayley–Menger `288·V₃²`, homogéneo cúbico (rango ≤ 2 en R²).
//!
//! Ambas familias son condiciones NECESARIAS de realizabilidad plana:
//! junto con la proyectivización al simplex (`y_j ≥ 0`, `Σ y_j = 1`,
//! válida por homogeneidad) forman el sistema que el B&B de `bnb`
//! refuta o retiene. Coeficientes en `i64` exactos (el CM₄ de un
//! coloring tiene coeficientes chicos, ver `max_abs_coef_sum`).

use std::collections::{BTreeMap, HashSet};

use crate::colorgraph::{Coloring, MAX_S};
use crate::dyadic::{DyInterval, Dyadic};

/// Término `coef · ∏ y_v^{exps[v]}` de un polinomio disperso.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Term {
    pub exps: [u8; MAX_S],
    pub coef: i64,
}

/// Polinomio disperso multivariado, términos ordenados por exponentes,
/// coeficientes no nulos.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Poly {
    pub terms: Vec<Term>,
}

impl Poly {
    fn from_map(map: BTreeMap<[u8; MAX_S], i64>) -> Poly {
        Poly {
            terms: map
                .into_iter()
                .filter(|&(_, c)| c != 0)
                .map(|(exps, coef)| Term { exps, coef })
                .collect(),
        }
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Grado total (los CM son homogéneos: todos los términos igual).
    pub fn degree(&self) -> u8 {
        self.terms
            .iter()
            .map(|t| t.exps.iter().sum::<u8>())
            .max()
            .unwrap_or(0)
    }

    /// `Σ |coef|` — insumo de la guarda anti-overflow del camino `i128`
    /// de `bnb`.
    pub fn abs_coef_sum(&self) -> u64 {
        self.terms.iter().map(|t| t.coef.unsigned_abs()).sum()
    }

    /// Evaluación exacta en enteros (oráculo de tests).
    pub fn eval_at_ints(&self, y: &[i64]) -> i128 {
        let mut acc: i128 = 0;
        for t in &self.terms {
            let mut m: i128 = t.coef as i128;
            for (v, &e) in t.exps.iter().enumerate() {
                for _ in 0..e {
                    m *= y[v] as i128;
                }
            }
            acc += m;
        }
        acc
    }

    /// Extensión de intervalos natural (por monomios) sobre una caja de
    /// intervalos diádicos NO NEGATIVOS — camino de REFERENCIA, usado
    /// por el verificador de certificados. Exacta (sin redondeo).
    pub fn eval_dyadic(&self, cell: &[DyInterval]) -> DyInterval {
        let mut acc = DyInterval::zero();
        for t in &self.terms {
            let mut m = DyInterval::point(Dyadic::one());
            for (v, &e) in t.exps.iter().enumerate() {
                if e > 0 {
                    m = m.mul(&cell[v].pow_nonneg(e));
                }
            }
            acc = acc.add(&m.mul_int(t.coef));
        }
        acc
    }

    /// Evaluación exacta en un punto diádico (para la forma de valor
    /// medio del verificador).
    pub fn eval_dyadic_point(&self, y: &[Dyadic]) -> Dyadic {
        let mut acc = Dyadic::zero();
        for t in &self.terms {
            let mut m = Dyadic::one();
            for (v, &e) in t.exps.iter().enumerate() {
                for _ in 0..e {
                    m = m.mul(&y[v]);
                }
            }
            acc = acc.add(&m.mul_int(t.coef));
        }
        acc
    }

    /// Derivada parcial exacta `∂P/∂y_v` (dispersa; coeficientes
    /// `coef·exp` siguen en `i64` sin riesgo: los CM tienen `Σ|coef|`
    /// chico y grado ≤ 5).
    pub fn derivative(&self, v: usize) -> Poly {
        let mut terms = Vec::new();
        for t in &self.terms {
            let e = t.exps[v];
            if e == 0 {
                continue;
            }
            let mut exps = t.exps;
            exps[v] = e - 1;
            terms.push(Term {
                exps,
                coef: t.coef * i64::from(e),
            });
        }
        // los términos derivados de términos distintos siguen siendo
        // distintos (mismo orden lex de exps tras decrementar la misma
        // coordenada… no necesariamente: recombinar por las dudas)
        let mut map: BTreeMap<[u8; MAX_S], i64> = BTreeMap::new();
        for t in terms {
            *map.entry(t.exps).or_insert(0) += t.coef;
        }
        Poly::from_map(map)
    }
}

/// Entrada de la matriz CM orlada: 0, 1 o una variable `y_c`.
#[derive(Clone, Copy)]
enum Entry {
    Zero,
    One,
    Var(u8),
}

/// Determinante simbólico de la matriz de Cayley–Menger orlada de `k`
/// puntos (`(k+1)×(k+1)`), con `color(i, j)` el color de la arista
/// `{p_i, p_j}`. Expansión por permutaciones (k ≤ 6 ⇒ ≤ 5040 términos).
fn cm_det(k: usize, color: impl Fn(usize, usize) -> u8) -> Poly {
    let dim = k + 1;
    assert!(dim <= 7, "cm_det: hasta CM₆");
    let mut mat = [[Entry::Zero; 7]; 7];
    #[allow(clippy::needless_range_loop)]
    for j in 1..dim {
        mat[0][j] = Entry::One;
        mat[j][0] = Entry::One;
    }
    #[allow(clippy::needless_range_loop)]
    for i in 1..dim {
        for j in 1..dim {
            if i != j {
                mat[i][j] = Entry::Var(color(i - 1, j - 1));
            }
        }
    }
    let mut acc: BTreeMap<[u8; MAX_S], i64> = BTreeMap::new();
    let mut cols = [false; 7];
    let mut exps = [0u8; MAX_S];
    det_rec(&mat, dim, 0, &mut cols, 1, &mut exps, &mut acc);
    Poly::from_map(acc)
}

fn det_rec(
    mat: &[[Entry; 7]; 7],
    dim: usize,
    row: usize,
    cols: &mut [bool; 7],
    sign: i64,
    exps: &mut [u8; MAX_S],
    acc: &mut BTreeMap<[u8; MAX_S], i64>,
) {
    if row == dim {
        *acc.entry(*exps).or_insert(0) += sign;
        return;
    }
    let mut skipped = 0; // columnas libres saltadas: paridad de la transposición
    for j in 0..dim {
        if cols[j] {
            continue;
        }
        let j_sign = if skipped % 2 == 0 { sign } else { -sign };
        skipped += 1;
        match mat[row][j] {
            Entry::Zero => continue,
            Entry::One => {
                cols[j] = true;
                det_rec(mat, dim, row + 1, cols, j_sign, exps, acc);
                cols[j] = false;
            }
            Entry::Var(c) => {
                cols[j] = true;
                exps[c as usize] += 1;
                det_rec(mat, dim, row + 1, cols, j_sign, exps, acc);
                exps[c as usize] -= 1;
                cols[j] = false;
            }
        }
    }
}

/// `CM₃` del triple `t` de `g`: el polinomio que debe ser `≥ 0`
/// (`= −D₃ = 16·área²`, Herón), homogéneo cuadrático.
pub fn cm3(g: &Coloring, t: [usize; 3]) -> Poly {
    let d3 = cm_det(3, |i, j| g.color(t[i], t[j]));
    Poly {
        terms: d3
            .terms
            .into_iter()
            .map(|mut term| {
                term.coef = -term.coef;
                term
            })
            .collect(),
    }
}

/// `CM₄` de la cuádrupla `q` de `g`: el polinomio que debe ser `= 0`
/// (`= D₄ = 288·V₃²` para distancias reales), homogéneo cúbico.
pub fn cm4(g: &Coloring, q: [usize; 4]) -> Poly {
    cm_det(4, |i, j| g.color(q[i], q[j]))
}

/// `CM₅` de una quíntupla: también `= 0` en R² (el volumen 4-dim de 5
/// puntos es 0 ya en R³ ⊃ R²; condición necesaria independiente sobre
/// `y` arbitrario). Homogéneo cuártico.
pub fn cm5(g: &Coloring, q: [usize; 5]) -> Poly {
    cm_det(5, |i, j| g.color(q[i], q[j]))
}

/// `CM₆` de una séxtupla: `= 0` en R². Homogéneo quíntico.
pub fn cm6(g: &Coloring, q: [usize; 6]) -> Poly {
    cm_det(6, |i, j| g.color(q[i], q[j]))
}

/// Sistema CM proyectivizado de un candidato: `eqs = 0 ∧ ges ≥ 0`
/// sobre el simplex `{y_j ≥ 0, Σ y_j = 1}` en `nvars` variables.
#[derive(Debug, Clone)]
pub struct CmSystem {
    pub nvars: usize,
    /// `CM₄ = 0` (deduplicados, sin idénticamente nulos).
    pub eqs: Vec<Poly>,
    /// `CM₃ ≥ 0` (deduplicados, sin triples monocromos — triviales).
    pub ges: Vec<Poly>,
}

impl CmSystem {
    /// Máx `Σ|coef|` sobre todas las restricciones (guarda `i128`).
    pub fn max_abs_coef_sum(&self) -> u64 {
        self.eqs
            .iter()
            .chain(self.ges.iter())
            .map(|p| p.abs_coef_sum())
            .max()
            .unwrap_or(0)
    }

    /// Máx grado sobre todas las restricciones (guarda `i128`).
    pub fn max_degree(&self) -> u8 {
        self.eqs
            .iter()
            .chain(self.ges.iter())
            .map(|p| p.degree())
            .max()
            .unwrap_or(1)
    }

    /// Cantidad total de restricciones (`ges` primero, después `eqs`;
    /// el índice global identifica la restricción en los certificados).
    pub fn num_constraints(&self) -> usize {
        self.ges.len() + self.eqs.len()
    }
}

/// Fuerza del sistema CM: hasta qué orden de subconjunto se agregan
/// las ecuaciones de rango. Todas son condiciones necesarias sound
/// (para k ≥ 4, el CM de k puntos coplanares es 0); más orden = más
/// poder de poda por caja, más costo por nodo.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmStrength {
    /// CM₃ ≥ 0 y CM₄ = 0 (base del diseño §2.5).
    Cm4,
    /// + CM₅ = 0 (cuárticas).
    Cm5,
    /// + CM₆ = 0 (quínticas).
    Cm6,
}

impl CmStrength {
    pub fn as_str(&self) -> &'static str {
        match self {
            CmStrength::Cm4 => "cm4",
            CmStrength::Cm5 => "cm5",
            CmStrength::Cm6 => "cm6",
        }
    }
}

/// Construye el sistema CM del coloring (diseño §2.5). Los triples
/// monocromos se omiten (CM₃ = 3y² ≥ 0, vacuo en el simplex); las
/// restricciones repetidas (mismo polinomio) se deduplican.
pub fn cm_system(g: &Coloring) -> CmSystem {
    cm_system_with(g, CmStrength::Cm4)
}

/// Recorre los subconjuntos de tamaño `k` de `0..n`.
fn for_subsets(n: usize, k: usize, mut f: impl FnMut(&[usize])) {
    let mut idx: Vec<usize> = (0..k).collect();
    if k > n {
        return;
    }
    loop {
        f(&idx);
        // siguiente combinación lexicográfica
        let mut i = k;
        loop {
            if i == 0 {
                return;
            }
            i -= 1;
            if idx[i] != i + n - k {
                break;
            }
        }
        if idx[i] == i + n - k {
            return;
        }
        idx[i] += 1;
        for j in (i + 1)..k {
            idx[j] = idx[j - 1] + 1;
        }
    }
}

/// [`cm_system`] con fuerza configurable.
pub fn cm_system_with(g: &Coloring, strength: CmStrength) -> CmSystem {
    let n = g.n();
    let nvars = g.num_colors();
    let mut ges = Vec::new();
    let mut eqs = Vec::new();
    let mut seen: HashSet<Vec<Term>> = HashSet::new();

    for_subsets(n, 3, |t| {
        let (cab, cac, cbc) = (
            g.color(t[0], t[1]),
            g.color(t[0], t[2]),
            g.color(t[1], t[2]),
        );
        if cab == cac && cab == cbc {
            return; // monocromo: trivial
        }
        let p = cm3(g, [t[0], t[1], t[2]]);
        if !p.is_zero() && seen.insert(p.terms.clone()) {
            ges.push(p);
        }
    });
    for_subsets(n, 4, |q| {
        let p = cm4(g, [q[0], q[1], q[2], q[3]]);
        if !p.is_zero() && seen.insert(p.terms.clone()) {
            eqs.push(p);
        }
    });
    if matches!(strength, CmStrength::Cm5 | CmStrength::Cm6) {
        for_subsets(n, 5, |q| {
            let p = cm5(g, [q[0], q[1], q[2], q[3], q[4]]);
            if !p.is_zero() && seen.insert(p.terms.clone()) {
                eqs.push(p);
            }
        });
    }
    if matches!(strength, CmStrength::Cm6) {
        for_subsets(n, 6, |q| {
            let p = cm6(g, [q[0], q[1], q[2], q[3], q[4], q[5]]);
            if !p.is_zero() && seen.insert(p.terms.clone()) {
                eqs.push(p);
            }
        });
    }
    CmSystem { nvars, eqs, ges }
}
