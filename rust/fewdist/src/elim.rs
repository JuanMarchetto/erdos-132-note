//! `elim` — eliminación por resultantes de sistemas polinomiales chicos
//! racionales (diseño `132/math/phase-c-design.md` §2.6-1(iv); contrato
//! paso 3 §3).
//!
//! Espejo multivariado de [`crate::cm::Poly`] con `BigInt`/`u16`
//! ([`MPoly`]): las resultantes desbordan `i64` y los grados desbordan
//! `u8`. Núcleo:
//!
//! - [`resultant`]: resultante de dos multivariados respecto de una
//!   variable, por eliminación fraction-free (Bareiss) sobre la matriz de
//!   Sylvester — cada pivote es un subresultante, así que el crecimiento
//!   de coeficientes queda acotado (NO es Euclides ingenuo). División
//!   exacta multivariada en cada paso.
//! - [`eliminate`]: eliminación iterada por pares de un subsistema
//!   cero-dimensional a un univariado `R(y) ≠ 0`, con detección de
//!   `R ≡ 0` y cambio lineal DETERMINISTA de coordenadas (matrices
//!   unimodulares de una secuencia sembrada por `seed`, sin RNG externo) y
//!   reintento; reporta `IdenticallyZero` si persiste (dimensión positiva).
//! - [`real_fiber`]: aislamiento de raíces reales de `R` (Sturm) y
//!   levantado por el sistema triangular, exacto en `Q(α)`; filtra los
//!   candidatos espurios verificando cada ecuación de `picked` en el
//!   cuerpo.
//!
//! Sin flotantes en ningún camino de decisión (regla del workspace): toda
//! la aritmética es `BigInt`/`BigRational` exacta.

#![allow(clippy::needless_range_loop)]

use crate::algnum::{
    guess_minpoly, rational_roots, sturm_count, sturm_isolate, AlgError, AlgNum, IntPoly,
    NumberField, RealRoot,
};
use crate::colorgraph::MAX_S;
use crate::dyadic::{Dyadic, DyInterval};
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::cmp::Ordering;

/// Término `coef · ∏ x_v^{exps[v]}` de un multivariado con `BigInt`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MTerm {
    pub exps: [u16; MAX_S],
    pub coef: BigInt,
}

/// Multivariado disperso sobre Z (espejo de [`crate::cm::Poly`] con
/// `BigInt`/`u16`). Invariantes: `terms` ordenados ascendente por el orden
/// lexicográfico de `exps`, coeficientes no nulos, sin monomios repetidos.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MPoly {
    pub nvars: usize,
    pub terms: Vec<MTerm>,
}

/// Cambio lineal de coordenadas UNIMODULAR (det ±1). `x_j = Σ_k
/// mat[j][k]·x'_k`. Identidad por defecto; se persiste en el certificado.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoordChange {
    pub mat: Vec<Vec<i64>>,
}

/// Opciones de [`eliminate`].
#[derive(Debug, Clone)]
pub struct ElimOpts {
    pub max_retries: u32,
    pub seed: u64,
}

impl Default for ElimOpts {
    fn default() -> Self {
        ElimOpts {
            max_retries: 8,
            seed: 1,
        }
    }
}

/// Errores de la eliminación / levantado.
#[derive(Debug, Clone)]
pub enum ElimError {
    /// `R ≡ 0` tras todos los reintentos ⇒ dimensión positiva presunta.
    IdenticallyZero { retries: u32 },
    DegreeOverflow,
    Alg(AlgError),
    Budget,
}

impl From<AlgError> for ElimError {
    fn from(e: AlgError) -> Self {
        ElimError::Alg(e)
    }
}

/// Resultado de una eliminación exitosa a univariado.
#[derive(Debug, Clone)]
pub struct ElimResult {
    pub picked: Vec<usize>,
    pub coord_change: CoordChange,
    pub var: usize,
    pub resultant: IntPoly,
    pub chain: Vec<Vec<MPoly>>,
}

/// Punto algebraico en coordenadas ORIGINALES deshomogeneizadas.
#[derive(Debug, Clone)]
pub struct AlgPoint {
    pub field: NumberField,
    pub coords: Vec<AlgNum>,
}

/// Presupuesto del levantado.
#[derive(Debug, Clone)]
pub struct LiftBudget {
    pub max_field_degree: usize,
    pub max_candidates: usize,
}

impl Default for LiftBudget {
    fn default() -> Self {
        LiftBudget {
            max_field_degree: 64,
            max_candidates: 4096,
        }
    }
}

// ── MPoly: construcción y normalización ────────────────────────────────

/// Orden lexicográfico de monomios (var 0 más significativa).
fn exp_cmp(a: &[u16; MAX_S], b: &[u16; MAX_S]) -> Ordering {
    a.cmp(b)
}

impl MPoly {
    /// Cero.
    pub fn zero(nvars: usize) -> MPoly {
        MPoly {
            nvars,
            terms: Vec::new(),
        }
    }

    /// Constante `c` (monomio nulo).
    pub fn constant(nvars: usize, c: BigInt) -> MPoly {
        if c.is_zero() {
            MPoly::zero(nvars)
        } else {
            MPoly {
                nvars,
                terms: vec![MTerm {
                    exps: [0; MAX_S],
                    coef: c,
                }],
            }
        }
    }

    /// Construye desde términos crudos: agrupa monomios, descarta ceros,
    /// ordena ascendente.
    pub fn from_terms(nvars: usize, raw: Vec<MTerm>) -> MPoly {
        let mut acc: Vec<MTerm> = Vec::new();
        for t in raw {
            match acc.iter_mut().find(|u| u.exps == t.exps) {
                Some(u) => u.coef += &t.coef,
                None => acc.push(t),
            }
        }
        acc.retain(|t| !t.coef.is_zero());
        acc.sort_by(|a, b| exp_cmp(&a.exps, &b.exps));
        MPoly { nvars, terms: acc }
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Grado en la variable `var`.
    pub fn deg_var(&self, var: usize) -> usize {
        self.terms
            .iter()
            .map(|t| t.exps[var] as usize)
            .max()
            .unwrap_or(0)
    }

    /// Término líder por el orden lexicográfico (mayor). `None` si cero.
    pub fn leading(&self) -> Option<&MTerm> {
        self.terms.last()
    }

    pub fn neg(&self) -> MPoly {
        MPoly {
            nvars: self.nvars,
            terms: self
                .terms
                .iter()
                .map(|t| MTerm {
                    exps: t.exps,
                    coef: -&t.coef,
                })
                .collect(),
        }
    }

    pub fn add(&self, o: &MPoly) -> MPoly {
        let mut raw = self.terms.clone();
        raw.extend(o.terms.iter().cloned());
        MPoly::from_terms(self.nvars.max(o.nvars), raw)
    }

    pub fn sub(&self, o: &MPoly) -> MPoly {
        self.add(&o.neg())
    }

    pub fn mul(&self, o: &MPoly) -> MPoly {
        let mut raw = Vec::with_capacity(self.terms.len() * o.terms.len());
        for a in &self.terms {
            for b in &o.terms {
                let mut exps = [0u16; MAX_S];
                for v in 0..MAX_S {
                    exps[v] = a.exps[v] + b.exps[v];
                }
                raw.push(MTerm {
                    exps,
                    coef: &a.coef * &b.coef,
                });
            }
        }
        MPoly::from_terms(self.nvars.max(o.nvars), raw)
    }

    /// División EXACTA `self / d` en `Z[x]` (asume `d | self`). `None` si
    /// no es exacta (bug: nunca ocurre en un PRS de subresultantes / Bareiss).
    pub fn exact_div(&self, d: &MPoly) -> Option<MPoly> {
        exact_div_impl(self, d)
    }
}

fn exact_div_impl(a: &MPoly, d: &MPoly) -> Option<MPoly> {
    if d.is_zero() {
        return None;
    }
    if a.is_zero() {
        return Some(MPoly::zero(a.nvars.max(d.nvars)));
    }
    let nvars = a.nvars.max(d.nvars);
    let dlt = d.leading().unwrap().clone();
    let mut rem = a.clone();
    let mut quo: Vec<MTerm> = Vec::new();
    while !rem.is_zero() {
        let rlt = rem.leading().unwrap().clone();
        // lt(d) debe dividir lt(rem): exponentes ≤ y coef divisible.
        let mut qexps = [0u16; MAX_S];
        for v in 0..MAX_S {
            if rlt.exps[v] < dlt.exps[v] {
                return None;
            }
            qexps[v] = rlt.exps[v] - dlt.exps[v];
        }
        let (qc, r) = rlt.coef.div_rem(&dlt.coef);
        if !r.is_zero() {
            return None;
        }
        let qterm = MTerm {
            exps: qexps,
            coef: qc,
        };
        // rem -= qterm · d  (cancela el término líder de rem).
        let qmono = MPoly {
            nvars,
            terms: vec![qterm.clone()],
        };
        rem = rem.sub(&qmono.mul(d));
        quo.push(qterm);
    }
    Some(MPoly::from_terms(nvars, quo))
}

/// Deshomogeneización `y₀ := 1`: sustituye la variable 0 por 1 y corre las
/// variables `1..ncolors` a `0..ncolors−1`.
pub fn dehomogenize(p: &crate::cm::Poly, ncolors: usize) -> MPoly {
    debug_assert!(ncolors >= 1);
    let nvars = ncolors - 1;
    let mut raw: Vec<MTerm> = Vec::with_capacity(p.terms.len());
    for t in &p.terms {
        // Sustituye y₀ := 1 (ignora exps[0]) y corre las variables
        // 1..ncolors a 0..ncolors−1.
        let mut exps = [0u16; MAX_S];
        for c in 1..ncolors {
            exps[c - 1] = t.exps[c] as u16;
        }
        raw.push(MTerm {
            exps,
            coef: BigInt::from(t.coef),
        });
    }
    MPoly::from_terms(nvars, raw)
}

/// Coeficientes de `f` vistos como univariado en `var`: índice `d` =
/// coeficiente de `var^d` (un `MPoly` sin `var`).
fn coeffs_in_var(f: &MPoly, var: usize) -> Vec<MPoly> {
    let d = f.deg_var(var);
    let mut buckets: Vec<Vec<MTerm>> = vec![Vec::new(); d + 1];
    for t in &f.terms {
        let e = t.exps[var] as usize;
        let mut ex = t.exps;
        ex[var] = 0;
        buckets[e].push(MTerm {
            exps: ex,
            coef: t.coef.clone(),
        });
    }
    buckets
        .into_iter()
        .map(|b| MPoly::from_terms(f.nvars, b))
        .collect()
}

/// `c^k` en el anillo de coeficientes (MPoly sin `var`).
fn mpoly_pow_nat(c: &MPoly, k: usize) -> MPoly {
    let mut r = MPoly::constant(c.nvars, BigInt::one());
    for _ in 0..k {
        r = r.mul(c);
    }
    r
}

/// Matriz de Sylvester de `f`, `g` en `var` (asume `m,n ≥ 1`). Entradas
/// `MPoly` libres de `var`. Tamaño `(m+n)²`, orden descendente.
fn sylvester_matrix(f: &MPoly, g: &MPoly, var: usize) -> Vec<Vec<MPoly>> {
    let fc = coeffs_in_var(f, var); // fc[k] = coef de var^k
    let gc = coeffs_in_var(g, var);
    let m = fc.len() - 1;
    let n = gc.len() - 1;
    let nvars = f.nvars.max(g.nvars);
    let size = m + n;
    let mut mat = vec![vec![MPoly::zero(nvars); size]; size];
    for i in 0..n {
        for k in 0..=m {
            mat[i][i + (m - k)] = fc[k].clone();
        }
    }
    for j in 0..m {
        for k in 0..=n {
            mat[n + j][j + (n - k)] = gc[k].clone();
        }
    }
    mat
}

/// Convención de resultante cuando algún grado en `var` es 0.
fn resultant_edge(f: &MPoly, g: &MPoly, var: usize) -> Option<MPoly> {
    if f.is_zero() || g.is_zero() {
        return Some(MPoly::zero(f.nvars.max(g.nvars)));
    }
    let m = f.deg_var(var);
    let n = g.deg_var(var);
    let nvars = f.nvars.max(g.nvars);
    match (m, n) {
        (0, 0) => Some(MPoly::constant(nvars, BigInt::one())),
        (0, _) => Some(mpoly_pow_nat(f, n)), // Res(c, g) = c^{deg g}
        (_, 0) => Some(mpoly_pow_nat(g, m)), // Res(f, c) = c^{deg f}
        _ => None,
    }
}

/// Determinante de una matriz cuadrada de `MPoly` por expansión de
/// cofactores (sin división; método de referencia).
fn cofactor_det(mat: &[Vec<MPoly>]) -> MPoly {
    let n = mat.len();
    let nvars = if n > 0 { mat[0][0].nvars } else { 0 };
    if n == 0 {
        return MPoly::constant(nvars, BigInt::one());
    }
    if n == 1 {
        return mat[0][0].clone();
    }
    let mut det = MPoly::zero(nvars);
    for j in 0..n {
        if mat[0][j].is_zero() {
            continue;
        }
        // menor sin fila 0 y columna j
        let minor: Vec<Vec<MPoly>> = mat[1..]
            .iter()
            .map(|row| {
                row.iter()
                    .enumerate()
                    .filter(|&(c, _)| c != j)
                    .map(|(_, e)| e.clone())
                    .collect()
            })
            .collect();
        let mut term = mat[0][j].mul(&cofactor_det(&minor));
        if j % 2 == 1 {
            term = term.neg();
        }
        det = det.add(&term);
    }
    det
}

/// Determinante de la matriz de Sylvester por cofactores (método
/// INDEPENDIENTE, sin división; cross-check de [`resultant`]).
pub fn sylvester_det(f: &MPoly, g: &MPoly, var: usize) -> MPoly {
    if let Some(r) = resultant_edge(f, g, var) {
        return r;
    }
    let mat = sylvester_matrix(f, g, var);
    cofactor_det(&mat)
}

/// Resultante de `f`, `g` respecto de `var` por eliminación fraction-free
/// (Bareiss) sobre la matriz de Sylvester: cada pivote es un subresultante,
/// las divisiones son exactas y el crecimiento de coeficientes queda
/// acotado (NO es Euclides ingenuo). Devuelve `0` si `Res ≡ 0`.
pub fn resultant(f: &MPoly, g: &MPoly, var: usize) -> MPoly {
    if let Some(r) = resultant_edge(f, g, var) {
        return r;
    }
    let mut mat = sylvester_matrix(f, g, var);
    let nvars = f.nvars.max(g.nvars);
    bareiss_det(&mut mat, nvars)
}

/// Eliminación fraction-free de Bareiss: determinante exacto con divisiones
/// exactas (subresultantes). `0` si la matriz es singular.
fn bareiss_det(mat: &mut [Vec<MPoly>], nvars: usize) -> MPoly {
    let n = mat.len();
    if n == 0 {
        return MPoly::constant(nvars, BigInt::one());
    }
    let mut prev = MPoly::constant(nvars, BigInt::one());
    let mut sign = 1i32;
    for k in 0..n - 1 {
        if mat[k][k].is_zero() {
            // busca pivote no nulo debajo
            let mut swap = None;
            for i in (k + 1)..n {
                if !mat[i][k].is_zero() {
                    swap = Some(i);
                    break;
                }
            }
            match swap {
                Some(i) => {
                    mat.swap(k, i);
                    sign = -sign;
                }
                None => return MPoly::zero(nvars), // columna nula ⇒ det 0
            }
        }
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let a = mat[i][j].mul(&mat[k][k]);
                let b = mat[i][k].mul(&mat[k][j]);
                let num = a.sub(&b);
                mat[i][j] = num
                    .exact_div(&prev)
                    .expect("Bareiss: división no exacta (bug)");
            }
            mat[i][k] = MPoly::zero(nvars);
        }
        prev = mat[k][k].clone();
    }
    let det = mat[n - 1][n - 1].clone();
    if sign < 0 {
        det.neg()
    } else {
        det
    }
}

/// Aplica un cambio de coordenadas: sustituye `x_j → Σ_k mat[j][k]·x'_k`.
fn mpoly_pow(base: &MPoly, e: u16) -> MPoly {
    let mut r = MPoly::constant(base.nvars, BigInt::one());
    for _ in 0..e {
        r = r.mul(base);
    }
    r
}

pub fn apply_coord_change(p: &MPoly, ch: &CoordChange) -> MPoly {
    let nvars = p.nvars;
    // Formas lineales L_j = Σ_k mat[j][k]·x'_k.
    let forms: Vec<MPoly> = (0..nvars)
        .map(|j| {
            let mut raw: Vec<MTerm> = Vec::new();
            for (k, &c) in ch.mat[j].iter().enumerate() {
                if c != 0 {
                    let mut exps = [0u16; MAX_S];
                    exps[k] = 1;
                    raw.push(MTerm {
                        exps,
                        coef: BigInt::from(c),
                    });
                }
            }
            MPoly::from_terms(nvars, raw)
        })
        .collect();
    let mut out = MPoly::zero(nvars);
    for t in &p.terms {
        let mut acc = MPoly::constant(nvars, t.coef.clone());
        for (j, form) in forms.iter().enumerate() {
            if t.exps[j] > 0 {
                acc = acc.mul(&mpoly_pow(form, t.exps[j]));
            }
        }
        out = out.add(&acc);
    }
    out
}

/// xorshift determinista (sin RNG externo).
fn xorshift(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

/// Matriz unimodular triangular superior determinista para el intento
/// `attempt` (≥ 1): diagonal 1, entradas por encima en `[−3, 3]`. det = 1.
fn coord_change_for(nvars: usize, seed: u64, attempt: u32) -> CoordChange {
    let mut state = seed
        .wrapping_add(attempt as u64)
        .wrapping_mul(0x9E37_79B9_7F4A_7C15)
        | 1;
    let mut mat = vec![vec![0i64; nvars]; nvars];
    for j in 0..nvars {
        mat[j][j] = 1;
        for k in (j + 1)..nvars {
            mat[j][k] = (xorshift(&mut state) % 7) as i64 - 3;
        }
    }
    CoordChange { mat }
}

/// Convierte un `MPoly` univariado en `var` a `IntPoly` (coeffs
/// ascendentes). `None` si depende de otra variable.
fn mpoly_to_intpoly(p: &MPoly, var: usize) -> Option<IntPoly> {
    let d = p.deg_var(var);
    let mut coeffs = vec![BigInt::zero(); d + 1];
    for t in &p.terms {
        for (v, &e) in t.exps.iter().enumerate() {
            if v != var && e != 0 {
                return None;
            }
        }
        coeffs[t.exps[var] as usize] = t.coef.clone();
    }
    Some(IntPoly::new(coeffs))
}

/// Una pasada de eliminación pareada en las coordenadas dadas, dejando la
/// variable 0. `Err(())` señala `Res ≡ 0` en alguna etapa.
#[allow(clippy::result_unit_err)]
fn eliminate_pass(
    polys: &[MPoly],
    nvars: usize,
) -> Result<(IntPoly, Vec<Vec<MPoly>>), ()> {
    let mut cur: Vec<MPoly> = polys.iter().filter(|p| !p.is_zero()).cloned().collect();
    let mut chain: Vec<Vec<MPoly>> = vec![cur.clone()];
    for v in (1..nvars).rev() {
        // pivote: primer polinomio con grado > 0 en v.
        let pivot_idx = cur.iter().position(|p| p.deg_var(v) > 0);
        let pivot = match pivot_idx {
            Some(i) => cur[i].clone(),
            None => continue, // v ausente: nada que eliminar
        };
        let mut next: Vec<MPoly> = Vec::new();
        for (i, other) in cur.iter().enumerate() {
            if i == pivot_idx.unwrap() {
                continue;
            }
            let r = resultant(&pivot, other, v);
            if r.is_zero() {
                return Err(()); // Res ≡ 0 en esta etapa
            }
            next.push(r);
        }
        cur = next;
        chain.push(cur.clone());
    }
    // Busca el univariado en var 0.
    let uni = cur
        .iter()
        .filter(|p| !p.is_zero())
        .find_map(|p| mpoly_to_intpoly(p, 0));
    match uni {
        Some(r) if !r.is_zero() => Ok((r, chain)),
        _ => Err(()),
    }
}

pub fn eliminate(
    eqs: &[MPoly],
    picked: &[usize],
    nvars: usize,
    opts: &ElimOpts,
) -> Result<ElimResult, ElimError> {
    let base: Vec<MPoly> = picked.iter().map(|&i| eqs[i].clone()).collect();
    for attempt in 0..=opts.max_retries {
        let coord_change = if attempt == 0 {
            CoordChange {
                mat: (0..nvars)
                    .map(|j| (0..nvars).map(|k| if j == k { 1 } else { 0 }).collect())
                    .collect(),
            }
        } else {
            coord_change_for(nvars, opts.seed, attempt)
        };
        let polys: Vec<MPoly> = if attempt == 0 {
            base.clone()
        } else {
            base.iter().map(|p| apply_coord_change(p, &coord_change)).collect()
        };
        if let Ok((resultant, chain)) = eliminate_pass(&polys, nvars) {
            return Ok(ElimResult {
                picked: picked.to_vec(),
                coord_change,
                var: 0,
                resultant,
                chain,
            });
        }
    }
    Err(ElimError::IdenticallyZero {
        retries: opts.max_retries,
    })
}

/// Evalúa un `MPoly` (todas las variables conocidas) en el cuerpo `k`.
fn eval_mpoly(k: &NumberField, p: &MPoly, vals: &[AlgNum]) -> AlgNum {
    let mut acc = k.from_rational(BigRational::zero());
    for t in &p.terms {
        let mut val = k.from_rational(BigRational::from(t.coef.clone()));
        for (v, &e) in t.exps.iter().enumerate() {
            if e > 0 {
                val = k.mul(&val, &k.pow(&vals[v], e as u64));
            }
        }
        acc = k.add(&acc, &val);
    }
    acc
}

/// Sustituye las variables conocidas en `q` y devuelve el univariado en `u`
/// (coeffs ascendentes en `k`). `None` si otra incógnita aparece.
fn poly_in_u(
    k: &NumberField,
    q: &MPoly,
    u: usize,
    known: &[Option<AlgNum>],
) -> Option<Vec<AlgNum>> {
    let d = q.deg_var(u);
    let mut coeffs = vec![k.from_rational(BigRational::zero()); d + 1];
    for t in &q.terms {
        let mut val = k.from_rational(BigRational::from(t.coef.clone()));
        for (v, &e) in t.exps.iter().enumerate() {
            if v == u || e == 0 {
                continue;
            }
            match &known[v] {
                Some(a) => val = k.mul(&val, &k.pow(a, e as u64)),
                None => return None,
            }
        }
        let idx = t.exps[u] as usize;
        coeffs[idx] = k.add(&coeffs[idx], &val);
    }
    Some(coeffs)
}

/// Convierte un `Vec de BigRational` a `IntPoly` primitivo.
fn rationals_to_intpoly(coeffs: &[BigRational]) -> IntPoly {
    let mut denom = BigInt::one();
    for c in coeffs {
        denom = denom.lcm(c.denom());
    }
    let ic: Vec<BigInt> = coeffs
        .iter()
        .map(|c| c.numer() * (&denom / c.denom()))
        .collect();
    IntPoly::new(ic).primitive_part()
}

/// Extrae el racional de un `AlgNum` de un cuerpo de grado 1 (Q).
fn algnum_as_rational(a: &AlgNum) -> BigRational {
    a.coeffs
        .first()
        .cloned()
        .unwrap_or_else(BigRational::zero)
}

// ── censo completo: elimina, aísla, levanta (con reintento de proyección) ──

/// Punto medio EXACTO de un intervalo diádico `[lo, hi]`.
fn dyadic_mid(lo: &Dyadic, hi: &Dyadic) -> Dyadic {
    let s = lo.add(hi);
    Dyadic::new(s.mantissa().clone(), s.exp() - 1)
}

/// Minpoly GENUINO de la raíz real aislada por `root` (cuyo `poly` es la
/// parte squarefree de un resultante, POSIBLEMENTE REDUCIBLE). Devuelve el
/// factor irreducible que contiene la raíz + su intervalo aislante:
/// - grado 1: ya es el minpoly (Q);
/// - raíz RACIONAL de un `poly` reducible: factor lineal `q·t − p` (⇒ `Q`);
/// - raíz irracional: se ADIVINA el factor por LLL y se VERIFICA EXACTO
///   (divide a `poly`, squarefree, aísla exactamente esta raíz);
/// - si nada se verifica: `poly` tal cual (irreducible ⇒ cuerpo genuino; si
///   fuese reducible, un `ZeroDivisor` posterior dispara reintento de
///   proyección — sound, nunca da un veredicto equivocado).
///
/// Esto ELIMINA la construcción `Q[t]/(rsf)` con `rsf` reducible (no es un
/// cuerpo): la causa raíz del gap V3 (raíces racionales de un resultante
/// reducible caían en `ZeroDivisor` y envenenaban el censo).
fn minpoly_of_root(root: &RealRoot) -> (IntPoly, DyInterval) {
    let p = &root.poly;
    let iv = root.interval.clone();
    if p.degree() == 1 {
        return (p.clone(), iv);
    }
    // ¿raíz racional de un poly reducible? ⇒ factor lineal, cuerpo = Q.
    for q in rational_roots(p) {
        if root.cmp_rational(&q) == Ordering::Equal {
            let lin = IntPoly::new(vec![-q.numer().clone(), q.denom().clone()]).primitive_part();
            return (lin, iv);
        }
    }
    // Raíz irracional: adivina el factor irreducible por LLL, VERIFICADO
    // exacto (guía no vinculante; el veredicto sale de la verificación).
    let mut r = root.clone();
    r.refine(160);
    let approx = dyadic_mid(r.interval.lo(), r.interval.hi());
    if let Some(m) = guess_minpoly(&approx, p.degree(), 256, 96) {
        if m.degree() >= 1
            && m.degree() <= p.degree()
            && m.squarefree_part() == m
            && p.exact_div(&m).is_some()
            && sturm_count(&m, iv.lo(), iv.hi()) == 1
        {
            return (m, iv);
        }
    }
    (p.clone(), iv) // fallback: irreducible ⇒ genuino; reducible ⇒ reintento
}

/// Levanta la fibra real sobre UNA raíz `root` del resultante de `res`,
/// EXACTO en el cuerpo genuino de la raíz ([`minpoly_of_root`]) + levantado
/// triangular por gcd sobre `Q(α)`. `Err(Budget)` señala una fibra de grado
/// ≥ 2 sobre un `Q(α)` genuino (proyección no separante) o un `ZeroDivisor`
/// (cuerpo mal construido): el llamador ([`solve_system`]) reintenta con
/// otra proyección.
pub fn real_fiber(
    res: &ElimResult,
    root: &RealRoot,
    eqs: &[MPoly],
    budget: &LiftBudget,
) -> Result<Vec<AlgPoint>, ElimError> {
    let nvars = res.coord_change.mat.len();
    // Ecuaciones en coordenadas NUEVAS.
    let eqs_new: Vec<MPoly> = eqs.iter().map(|p| apply_coord_change(p, &res.coord_change)).collect();
    let (minpoly, iv) = minpoly_of_root(root);
    let k = NumberField::new(minpoly, iv)?;
    let varval = k.gen();
    let mut known: Vec<Option<AlgNum>> = vec![None; nvars];
    known[res.var] = Some(varval);
    let mut out: Vec<AlgPoint> = Vec::new();
    lift_rec(&k, known, &eqs_new, res, budget, &mut out)?;
    Ok(out)
}

// ── gcd de polinomios univariados con coeficientes en Q(α) ─────────────
//
// Euclides exacto en `K[x]` (`K = Q(α)`): despeja el factor lineal común de
// TODAS las ecuaciones en una incógnita (más robusto que mirar una sola
// ecuación: en posición de shape la relación de grado 1 es el gcd, aunque
// cada ecuación tenga factores espurios de grado mayor). `Err(Budget)` si el
// líder no es invertible (minpoly reducible: divisor de cero ⇒ reintento).

fn an_trim(k: &NumberField, c: &mut Vec<AlgNum>) {
    while c.last().is_some_and(|a| k.is_zero(a)) {
        c.pop();
    }
}

fn an_rem(k: &NumberField, a: &[AlgNum], b: &[AlgNum]) -> Result<Vec<AlgNum>, ElimError> {
    let mut r = a.to_vec();
    an_trim(k, &mut r);
    let mut bb = b.to_vec();
    an_trim(k, &mut bb);
    if bb.is_empty() {
        return Err(ElimError::Budget);
    }
    let bdeg = bb.len() - 1;
    let lc_inv = k.inv(&bb[bdeg]).map_err(|_| ElimError::Budget)?;
    while r.len() > bdeg {
        let rdeg = r.len() - 1;
        let shift = rdeg - bdeg;
        let coef = k.mul(&r[rdeg], &lc_inv);
        for (j, bc) in bb.iter().enumerate() {
            let s = k.mul(&coef, bc);
            r[shift + j] = k.sub(&r[shift + j], &s);
        }
        an_trim(k, &mut r);
    }
    Ok(r)
}

fn an_gcd(k: &NumberField, a: &[AlgNum], b: &[AlgNum]) -> Result<Vec<AlgNum>, ElimError> {
    let mut x = a.to_vec();
    an_trim(k, &mut x);
    let mut y = b.to_vec();
    an_trim(k, &mut y);
    while !y.is_empty() {
        let r = an_rem(k, &x, &y)?;
        x = y;
        y = r;
    }
    Ok(x)
}

/// gcd sobre `K` de las representaciones univariadas en `u` (con las
/// incógnitas `known` sustituidas) de TODAS las `candidates` que resultan
/// univariadas en `u`. `Ok(None)` si ninguna aporta información sobre `u`.
fn gcd_in_var(
    k: &NumberField,
    candidates: &[MPoly],
    u: usize,
    known: &[Option<AlgNum>],
) -> Result<Option<Vec<AlgNum>>, ElimError> {
    let mut acc: Option<Vec<AlgNum>> = None;
    for q in candidates {
        let Some(mut c) = poly_in_u(k, q, u, known) else {
            continue;
        };
        an_trim(k, &mut c);
        if c.len() <= 1 {
            continue; // constante en u: sin información
        }
        acc = Some(match acc {
            None => c,
            Some(prev) => an_gcd(k, &prev, &c)?,
        });
    }
    Ok(acc)
}

fn lift_rec(
    k: &NumberField,
    known: Vec<Option<AlgNum>>,
    eqs_new: &[MPoly],
    res: &ElimResult,
    budget: &LiftBudget,
    out: &mut Vec<AlgPoint>,
) -> Result<(), ElimError> {
    if k.degree() > budget.max_field_degree {
        return Err(ElimError::Budget);
    }
    let nvars = known.len();
    // ¿todo determinado?
    if known.iter().all(|o| o.is_some()) {
        let vals: Vec<AlgNum> = known.iter().map(|o| o.clone().unwrap()).collect();
        // verificación exacta: cada eq (coords nuevas) = 0.
        for e in eqs_new {
            if !k.is_zero(&eval_mpoly(k, e, &vals)) {
                return Ok(()); // candidato espurio: se descarta
            }
        }
        // deshace el cambio de coordenadas: coords_orig[j] = Σ mat[j][k] vals[k].
        let coords: Vec<AlgNum> = (0..nvars)
            .map(|j| {
                let mut acc = k.from_rational(BigRational::zero());
                for kk in 0..nvars {
                    let c = res.coord_change.mat[j][kk];
                    if c != 0 {
                        let term = k.mul_rat(&vals[kk], &BigRational::from(BigInt::from(c)));
                        acc = k.add(&acc, &term);
                    }
                }
                acc
            })
            .collect();
        out.push(AlgPoint {
            field: k.clone(),
            coords,
        });
        return Ok(());
    }
    // Candidatos: ecuaciones + diferencias por pares (aíslan más relaciones).
    let candidates: Vec<MPoly> = {
        let mut c: Vec<MPoly> = eqs_new.to_vec();
        for i in 0..eqs_new.len() {
            for j in (i + 1)..eqs_new.len() {
                c.push(eqs_new[i].sub(&eqs_new[j]));
            }
        }
        c
    };
    // (A) ¿alguna incógnita queda LINEAL (gcd de grado 1) sobre K?
    // Guardamos la mejor candidata a ramificar (gcd de grado ≥ 2).
    let mut branch: Option<(usize, Vec<AlgNum>)> = None;
    let mut saw_unknown_with_info = false;
    for u in 0..nvars {
        if known[u].is_some() {
            continue;
        }
        let Some(g) = gcd_in_var(k, &candidates, u, &known)? else {
            continue; // u sin información todavía (depende de otras incógnitas)
        };
        saw_unknown_with_info = true;
        let deg = g.len() - 1; // an_trim ⇒ g no vacío, líder ≠ 0
        if deg == 0 {
            // gcd = constante ≠ 0 ⇒ las ecuaciones en u no tienen raíz común
            // ⇒ esta asignación parcial es inconsistente: sin solución.
            return Ok(());
        }
        if deg == 1 {
            let inv_lead = k.inv(&g[1]).map_err(|_| ElimError::Budget)?;
            let val = k.mul(&k.neg(&g[0]), &inv_lead);
            let mut kn = known.clone();
            kn[u] = Some(val);
            return lift_rec(k, kn, eqs_new, res, budget, out);
        }
        // deg ≥ 2: candidata a ramificar (elige el gcd de menor grado).
        match &branch {
            Some((_, bg)) if bg.len() <= g.len() => {}
            _ => branch = Some((u, g)),
        }
    }
    // (B) ninguna incógnita lineal: ramificar sobre el gcd de grado ≥ 2.
    let Some((u, g)) = branch else {
        // No hay incógnita determinable: si ninguna tenía información,
        // el orden de despeje no alcanza (degeneración) ⇒ conservador.
        if saw_unknown_with_info {
            return Ok(()); // todas inconsistentes (ya podadas arriba)
        }
        return Err(ElimError::Budget);
    };
    if k.degree() == 1 {
        // K = Q: el gcd tiene coeficientes racionales ⇒ IntPoly ⇒ Sturm;
        // cada raíz real da un cuerpo GENUINO (minpoly_of_root, no `rsf`).
        let rats: Vec<BigRational> = g.iter().map(algnum_as_rational).collect();
        let ip = rationals_to_intpoly(&rats);
        let roots = sturm_isolate(&ip.squarefree_part());
        if roots.len() > budget.max_candidates {
            return Err(ElimError::Budget);
        }
        for r in &roots {
            let (minpoly, iv) = minpoly_of_root(r);
            let newk = NumberField::new(minpoly, iv)?;
            // reembebe las conocidas (racionales, K = Q) en newk.
            let mut kn: Vec<Option<AlgNum>> = known
                .iter()
                .map(|o| o.as_ref().map(|a| newk.from_rational(algnum_as_rational(a))))
                .collect();
            kn[u] = Some(newk.gen());
            lift_rec(&newk, kn, eqs_new, res, budget, out)?;
        }
        Ok(())
    } else {
        // Fibra de grado ≥ 2 sobre un Q(α) genuino: proyección no separante.
        // El censo lo resuelve reintentando con otra proyección (solve_system).
        Err(ElimError::Budget)
    }
}

/// Cota de subsistemas cuadrados a probar (evita el blowup combinatorio de
/// `C(neqs, nvars)` en sistemas grandes; para s=3, `neqs ≲ 15`, `nvars = 2`,
/// `C(15,2) = 105 < 256`, así que se prueban todos).
const MAX_SUBSYSTEMS: usize = 256;

/// Genera hasta `MAX_SUBSYSTEMS` subconjuntos de tamaño `nvars` de
/// `0..neqs`, en orden lexicográfico (los que involucran ecuaciones de
/// índice bajo primero — típicamente los más simples). El primero es
/// `0..nvars` (comportamiento histórico).
fn square_subsystems(neqs: usize, nvars: usize) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> = Vec::new();
    if nvars == 0 || nvars > neqs {
        return out;
    }
    let mut idx: Vec<usize> = (0..nvars).collect();
    loop {
        out.push(idx.clone());
        if out.len() >= MAX_SUBSYSTEMS {
            break;
        }
        // siguiente combinación lexicográfica.
        let mut i = nvars;
        loop {
            if i == 0 {
                return out;
            }
            i -= 1;
            if idx[i] != i + neqs - nvars {
                idx[i] += 1;
                for j in (i + 1)..nvars {
                    idx[j] = idx[j - 1] + 1;
                }
                break;
            }
        }
    }
    out
}

/// Censo COMPLETO de las soluciones reales del sistema `eqs` (cero-
/// dimensional, sobredeterminado), robusto a subsistemas/proyecciones
/// degenerados. Devuelve TODOS los puntos reales (en coordenadas originales
/// deshomogeneizadas) o `Err` si ningún subsistema del presupuesto separa
/// (⇒ censo incompleto ⇒ el llamador es conservador).
///
/// Estrategia: prueba distintos SUBSISTEMAS cuadrados (elige `nvars` de las
/// `neqs` ecuaciones) para la eliminación. Las soluciones de CUALQUIER
/// subsistema ⊇ las del sistema completo, así que su resultante `R` captura
/// TODA proyección real; cada raíz se levanta por gcd sobre el sistema
/// COMPLETO (`eqs`) y se filtra exacto. Un subsistema puede dar una fibra de
/// grado ≥ 2 sobre un `Q(α)` genuino (proyección no separante ⇒ `Err`) —
/// pero OTRO subsistema típicamente separa con fibras de grado 1 (evita la
/// torre cuadrática). `eliminate` reintenta además cambios de coordenadas
/// ante `R ≡ 0` (subsistema de dimensión positiva). El primer subsistema que
/// levanta limpio es una respuesta completa (todos dan el MISMO conjunto
/// solución en coordenadas originales).
pub fn solve_system(
    eqs: &[MPoly],
    nvars: usize,
    opts: &ElimOpts,
    budget: &LiftBudget,
) -> Result<Vec<AlgPoint>, ElimError> {
    let mut last_err = ElimError::IdenticallyZero {
        retries: opts.max_retries,
    };
    for picked in square_subsystems(eqs.len(), nvars) {
        // `eliminate` reintenta cambios de coordenadas ante `R ≡ 0`.
        let er = match eliminate(eqs, &picked, nvars, opts) {
            Ok(er) => er,
            Err(e) => {
                last_err = e;
                continue;
            }
        };
        match lift_all_roots(&er, eqs, budget) {
            Ok(pts) => return Ok(pts),
            Err(e) => {
                last_err = e; // fibra no separante / ZeroDivisor / presupuesto
                continue;
            }
        }
    }
    Err(last_err)
}

/// Levanta TODAS las raíces reales del resultante de `er` (cada una en su
/// cuerpo genuino). Propaga `Err` de cualquier fibra (⇒ reintento de
/// proyección en [`solve_system`]).
fn lift_all_roots(
    er: &ElimResult,
    eqs: &[MPoly],
    budget: &LiftBudget,
) -> Result<Vec<AlgPoint>, ElimError> {
    let rsf = er.resultant.squarefree_part();
    let roots = sturm_isolate(&rsf);
    let mut out: Vec<AlgPoint> = Vec::new();
    for root in &roots {
        out.extend(real_fiber(er, root, eqs, budget)?);
    }
    Ok(out)
}
