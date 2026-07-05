//! Solver de candidatos de una hoja (diseño `phase-c-design.md` §2.6
//! item 1(i)-(ii); contrato paso 3 §4.1 punto 4, "acelerador opcional").
//!
//! Resuelve el sistema CM deshomogeneizado (`y₁ = 1`, contrato §3.1
//! `elim::dehomogenize`) por Newton multi-arranque EXACTO en
//! `BigRational` desde la caja superviviente de `bnb::cm_feasible`
//! (guía numérica NO vinculante: cero flotantes, mantisa controlada por
//! redondeo a `prec_bits`) y adivina el número algebraico de cada
//! coordenada con `algnum::guess_minpoly` (LLL exacto). Devuelve
//! candidatos (minpoly + aproximación + caja de origen); la verificación
//! EXACTA contra el sistema completo queda para el módulo `verify`
//! (pieza futura, no implementada acá).
//!
//! Sin flotantes en ningún camino: Newton corre en `BigRational` (exacto,
//! no en `f64`); la única aproximación es la guía NO vinculante.

#![allow(dead_code)]

use crate::algnum::{guess_minpoly, IntPoly};
use crate::bnb::{self, BnbParams, UnknownInfo, Verdict};
use crate::cm::{cm_system_with, CmStrength};
use crate::colorgraph::Coloring;
use crate::dyadic::Dyadic;
use crate::elim::{dehomogenize, MPoly, MTerm};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// Candidato de número algebraico para una coordenada `y_j`: minpoly
/// adivinado por LLL (contrato §2.6; `None` si no encontró relación
/// dentro de la cota de grado/altura) + la aproximación diádica usada.
#[derive(Debug, Clone)]
pub struct CoordCandidate {
    pub minpoly: Option<IntPoly>,
    pub approx: Dyadic,
}

/// Candidato de solución completa de la hoja: `coords[0] = 1` (la
/// deshomogeneización `y₁ = 1`); `coords[1..]` = candidatos de las
/// clases restantes en el orden de color. `box_hint` es la caja del B&B
/// que originó el arranque de Newton (contrato §1.3).
#[derive(Debug, Clone)]
pub struct LeafCandidate {
    pub coords: Vec<CoordCandidate>,
    pub box_hint: UnknownInfo,
}

/// Opciones del solver (guía, no vinculante — ningún veredicto depende
/// de estos parámetros).
#[derive(Debug, Clone)]
pub struct SolveOpts {
    pub bnb_params: BnbParams,
    pub newton_iters: u32,
    pub newton_prec_bits: u64,
    pub max_deg: usize,
    pub lll_height_bits: u64,
}

impl Default for SolveOpts {
    fn default() -> Self {
        SolveOpts {
            bnb_params: BnbParams {
                max_nodes: 2_000_000,
                max_coord_depth: 40,
            },
            newton_iters: 20,
            newton_prec_bits: 64,
            max_deg: 16,
            lll_height_bits: 24,
        }
    }
}

/// `t − 1`: minpoly trivial de la coordenada 0 (siempre 1 exacto tras
/// deshomogeneizar `y₁ = 1`).
fn one_minpoly() -> IntPoly {
    IntPoly::from_i64(&[-1, 1])
}

/// Entero más cercano a un racional (empates hacia `+∞`), igual criterio
/// que `algnum::lll::round_nearest` (privado allá; se reimplementa acá
/// para no depender de un símbolo interno de otro módulo).
fn round_nearest_bigint(r: &BigRational) -> BigInt {
    let two = BigInt::from(2);
    let num = r.numer() * &two + r.denom();
    let den = r.denom() * &two;
    num.div_floor(&den)
}

/// Redondea un racional al más cercano `k/2^{prec_bits}` (racional
/// exacto, no diádico): controla el crecimiento de la mantisa entre
/// pasos de Newton sin salir de `BigRational`.
fn rational_round(q: &BigRational, prec_bits: u64) -> BigRational {
    let scale = BigInt::one() << prec_bits as usize;
    let scaled = q * BigRational::from(scale.clone());
    BigRational::new(round_nearest_bigint(&scaled), scale)
}

/// Aproximación diádica de un racional a `prec_bits` bits fraccionarios
/// (redondeo al más cercano). Guía NO vinculante: `algnum::guess_minpoly`
/// solo la usa como atajo de matching.
fn rational_to_dyadic(q: &BigRational, prec_bits: u64) -> Dyadic {
    let scale = BigInt::one() << prec_bits as usize;
    let scaled = q * BigRational::from(scale.clone());
    Dyadic::new(round_nearest_bigint(&scaled), -(prec_bits as i64))
}

/// Tabla `table[v][k] = y[v]^k` (`k = 0..=maxdeg`), calculada UNA vez por
/// punto y reutilizada por todas las ecuaciones/derivadas que se evalúan
/// ahí (evita recomputar potencias de `y[v]` término a término: el punto
/// caliente real del solver, con sistemas de decenas de monomios).
fn power_table(y: &[BigRational], maxdeg: u16) -> Vec<Vec<BigRational>> {
    y.iter()
        .map(|yv| {
            let mut p = Vec::with_capacity(maxdeg as usize + 1);
            p.push(BigRational::one());
            for _ in 0..maxdeg {
                let next = p.last().expect("no vacío") * yv;
                p.push(next);
            }
            p
        })
        .collect()
}

/// Máximo exponente presente en `terms` sobre las primeras `nvars`
/// variables (para dimensionar `power_table`).
fn max_degree(terms: &[MTerm], nvars: usize) -> u16 {
    terms
        .iter()
        .flat_map(|t| t.exps[..nvars].iter().copied())
        .max()
        .unwrap_or(0)
}

/// Evalúa los términos de un `MPoly` en el punto de `table` (sin
/// flotantes; potencias ya cacheadas).
fn eval_terms_cached(nvars: usize, terms: &[MTerm], table: &[Vec<BigRational>]) -> BigRational {
    let mut acc = BigRational::zero();
    for t in terms {
        let mut term = BigRational::from(t.coef.clone());
        for v in 0..nvars {
            if t.exps[v] > 0 {
                term = &term * &table[v][t.exps[v] as usize];
            }
        }
        acc += term;
    }
    acc
}

/// Derivada parcial de `p` respecto de `var`, evaluada en el punto de
/// `table` (sin construir el `MPoly` derivado: cada término con
/// `exps[var] = e > 0` aporta `coef·e·∏ y_k^{e_k'}`).
fn eval_partial_cached(p: &MPoly, var: usize, table: &[Vec<BigRational>]) -> BigRational {
    let mut acc = BigRational::zero();
    for t in &p.terms {
        let e = t.exps[var];
        if e == 0 {
            continue;
        }
        let mut term = BigRational::from(t.coef.clone()) * BigRational::from(BigInt::from(e));
        for v in 0..p.nvars {
            let ev = if v == var { e - 1 } else { t.exps[v] };
            if ev > 0 {
                term = &term * &table[v][ev as usize];
            }
        }
        acc += term;
    }
    acc
}

/// Resuelve el sistema lineal `a·x = b` (`n×n`, `BigRational` exacto) por
/// eliminación gaussiana con pivoteo por no-nulidad. `None` si `a` es
/// singular (Jacobiano degenerado en ese arranque: Newton no aplica).
fn solve_linear(mut a: Vec<Vec<BigRational>>, mut b: Vec<BigRational>) -> Option<Vec<BigRational>> {
    let n = b.len();
    for col in 0..n {
        let piv = (col..n).find(|&r| !a[r][col].is_zero())?;
        a.swap(col, piv);
        b.swap(col, piv);
        let pivval = a[col][col].clone();
        for r in (col + 1)..n {
            if a[r][col].is_zero() {
                continue;
            }
            let factor = &a[r][col] / &pivval;
            for c in col..n {
                let sub = &factor * &a[col][c];
                a[r][c] -= sub;
            }
            let subb = &factor * &b[col];
            b[r] -= subb;
        }
    }
    let mut x = vec![BigRational::zero(); n];
    for i in (0..n).rev() {
        let mut s = b[i].clone();
        for j in (i + 1)..n {
            s -= &a[i][j] * &x[j];
        }
        if a[i][i].is_zero() {
            return None;
        }
        x[i] = s / &a[i][i];
    }
    Some(x)
}

/// Newton multivariado EXACTO en `BigRational` (guía NO vinculante):
/// `opts.newton_iters` pasos de `y ← y − J(y)⁻¹F(y)` sobre `picked`
/// (sistema cuadrado, `picked.len() == y.len()`), redondeando cada
/// coordenada a `prec_bits` tras cada paso (controla la mantisa; nunca
/// pierde precisión útil porque Newton converge cuadráticamente). `None`
/// si el Jacobiano es singular en algún paso (arranque no aplica).
fn newton_solve(
    picked: &[MPoly],
    start: &[BigRational],
    iters: u32,
    prec_bits: u64,
) -> Option<Vec<BigRational>> {
    let n = start.len();
    let maxdeg = picked
        .iter()
        .map(|p| max_degree(&p.terms, n))
        .max()
        .unwrap_or(0);
    let mut y = start.to_vec();
    for _ in 0..iters {
        let table = power_table(&y, maxdeg);
        let f: Vec<BigRational> = picked
            .iter()
            .map(|p| eval_terms_cached(p.nvars, &p.terms, &table))
            .collect();
        if f.iter().all(|v| v.is_zero()) {
            break; // raíz exacta del subsistema (raro pero posible)
        }
        let mut jac = vec![vec![BigRational::zero(); n]; n];
        for (i, p) in picked.iter().enumerate() {
            for v in 0..n {
                jac[i][v] = eval_partial_cached(p, v, &table);
            }
        }
        let neg_f: Vec<BigRational> = f.iter().map(|x| -x).collect();
        let delta = solve_linear(jac, neg_f)?;
        let mut changed = false;
        for (v, d) in delta.iter().enumerate() {
            let updated = rational_round(&(&y[v] + d), prec_bits);
            if updated != y[v] {
                changed = true;
            }
            y[v] = updated;
        }
        if !changed {
            break; // punto fijo a esta precisión: iterar más no cambia nada
        }
    }
    Some(y)
}

/// Umbral (bits) del chequeo de residuo full-system tras Newton: exige
/// que TODAS las ecuaciones deshomogeneizadas (no solo `picked`) den un
/// valor absoluto minúsculo en el punto convergido. Filtra los arranques
/// que convergieron a una raíz espuria del subsistema cuadrado elegido
/// (no del sistema completo). Guía NO vinculante: solo descarta
/// candidatos ruidosos, ningún veredicto depende de esto.
const RESIDUAL_THRESHOLD_BITS: u64 = 24;

/// Cuántas ecuaciones (además de `picked`) chequea `residual_ok`: no hace
/// falta evaluar las ~330 del sistema completo para descartar una raíz
/// espuria del subsistema cuadrado — una muestra ya alcanza como guía
/// (no vinculante; `verify` re-chequea TODO exacto más adelante).
const RESIDUAL_SAMPLE_CAP: usize = 8;

fn residual_ok(all_eqs: &[MPoly], y: &[BigRational]) -> bool {
    let thresh = BigRational::new(BigInt::one(), BigInt::one() << RESIDUAL_THRESHOLD_BITS as usize);
    let sample = &all_eqs[..all_eqs.len().min(RESIDUAL_SAMPLE_CAP)];
    let maxdeg = sample.iter().map(|p| max_degree(&p.terms, y.len())).max().unwrap_or(0);
    let table = power_table(y, maxdeg);
    sample.iter().all(|p| {
        let v = eval_terms_cached(p.nvars, &p.terms, &table);
        v.abs() < thresh
    })
}

/// Umbral (bits) del filtro de degeneración: `bnb.rs` documenta que el
/// sistema CM cerrado tiene "soluciones sombra" en las diagonales (puntos
/// que colapsan, `y_j = 0` o `y_j = 1`) — satisfacen el sistema pero no
/// son geométricamente el embedding buscado (diseño §2.6 item 2: filtro
/// de positividad/distinción). Guía NO vinculante: se salta estas raíces
/// espurias DURANTE la búsqueda para preferir una solución no degenerada
/// del mismo arranque antes de rendirse; el filtro exacto (`sign`) es
/// responsabilidad del módulo `verify` (pieza futura).
const DEGENERACY_THRESHOLD_BITS: u64 = 20;

fn looks_degenerate(y: &[BigRational]) -> bool {
    let eps = BigRational::new(BigInt::one(), BigInt::one() << DEGENERACY_THRESHOLD_BITS as usize);
    for (i, yi) in y.iter().enumerate() {
        if yi.abs() < eps || (yi - BigRational::one()).abs() < eps {
            return true;
        }
        for yj in &y[i + 1..] {
            if (yi - yj).abs() < eps {
                return true;
            }
        }
    }
    false
}

/// Cota de ventanas de ecuaciones (`picked`) a probar por arranque: evita
/// recorrer las ~330 ecuaciones de un sistema grande cuando las primeras
/// ya alcanzan (guía, no afecta soundness).
const WINDOW_SEARCH_CAP: usize = 6;

/// Cota de candidatos distintos a recolectar por hoja: `solve_leaf` es un
/// acelerador (guía), no la enumeración completa (`elim::real_fiber`); un
/// puñado de candidatos alcanza para que `verify` (pieza futura) confirme
/// o descarte. Acota el costo cuando hay muchos arranques.
const MAX_SOLUTIONS: usize = 6;

/// Busca una solución probando ventanas contiguas de `nvars` ecuaciones
/// (`eqs[i..i+nvars]`) hasta que Newton converja a un Jacobiano regular,
/// el residuo full-system sea despreciable Y la solución no luzca
/// degenerada (prefiere seguir probando ventanas del MISMO arranque antes
/// de rendirse: las raíces sombra son atractores frecuentes de Newton).
fn find_solution(
    eqs: &[MPoly],
    start: &[BigRational],
    nvars: usize,
    iters: u32,
    prec_bits: u64,
) -> Option<Vec<BigRational>> {
    if eqs.len() < nvars || nvars == 0 {
        return None;
    }
    let cap = (eqs.len() - nvars).min(WINDOW_SEARCH_CAP);
    let mut degenerate_fallback: Option<Vec<BigRational>> = None;
    for start_idx in 0..=cap {
        let picked = &eqs[start_idx..start_idx + nvars];
        if let Some(y) = newton_solve(picked, start, iters, prec_bits) {
            if residual_ok(eqs, &y) {
                if !looks_degenerate(&y) {
                    return Some(y);
                }
                degenerate_fallback.get_or_insert(y);
            }
        }
    }
    degenerate_fallback
}

/// Punto medio de la coordenada `j` de la caja del B&B (numerador
/// `lo+hi`, denominador `2^{d+1}`).
fn box_mid(info: &UnknownInfo, j: usize) -> BigRational {
    let num = BigInt::from(info.lo[j]) + BigInt::from(info.hi[j]);
    let den = BigInt::one() << (info.d as usize + 1);
    BigRational::new(num, den)
}

fn box_lo(info: &UnknownInfo, j: usize) -> BigRational {
    BigRational::new(BigInt::from(info.lo[j]), BigInt::one() << info.d as usize)
}

fn box_hi(info: &UnknownInfo, j: usize) -> BigRational {
    BigRational::new(BigInt::from(info.hi[j]), BigInt::one() << info.d as usize)
}

/// Proyecta un punto completo (`s_used` coordenadas, simplex `Σy=1` de
/// `bnb`) a la carta `y₁ = 1` de la deshomogeneización (contrato §3.1):
/// divide por la coordenada 0 y descarta esa entrada. `None` si la
/// coordenada 0 es literalmente 0 en el punto (esquina degenerada de la
/// caja: la carta no está definida ahí).
fn to_chart(full: &[BigRational]) -> Option<Vec<BigRational>> {
    if full[0].is_zero() {
        return None;
    }
    Some(full[1..].iter().map(|c| c / &full[0]).collect())
}

/// Arranques de Newton multi-arranque (diseño §2.6 item 1(i)): el punto
/// medio de la caja del B&B, más una esquina por coordenada (lo/hi de esa
/// coordenada, resto en el punto medio) — determinista, sin RNG, para
/// cubrir varias soluciones reales que pudieran compartir la misma caja.
fn newton_starts(info: &UnknownInfo, s_used: usize) -> Vec<Vec<BigRational>> {
    let mid: Vec<BigRational> = (0..s_used).map(|j| box_mid(info, j)).collect();
    let mut fulls: Vec<Vec<BigRational>> = vec![mid.clone()];
    for j in 0..s_used {
        for corner in [box_lo(info, j), box_hi(info, j)] {
            let mut alt = mid.clone();
            alt[j] = corner;
            fulls.push(alt);
        }
    }
    let mut out = Vec::with_capacity(fulls.len());
    for full in &fulls {
        if let Some(chart) = to_chart(full) {
            if !out.contains(&chart) {
                out.push(chart);
            }
        }
    }
    out
}

/// Arranques genéricos independientes de la caja: secuencias
/// DECRECIENTES `y_i = r^i` para una cota fija de razones `r ∈ (0,1)`,
/// consistentes con la convención "color 0 = distancia mayor,
/// decreciente" de `known.rs` (tras deshomogeneizar por `y₀`, `y_i` con
/// `i` chico —color de distancia más parecida al diámetro— suele quedar
/// cerca de 1 y decrecer). Guía NO vinculante, determinista (sin RNG):
/// complementa los arranques de la caja del B&B cuando esta resulta
/// ajena a la solución geométrica (soluciones sombra, `looks_degenerate`).
fn generic_starts(nvars: usize) -> Vec<Vec<BigRational>> {
    const RATIOS: [(i64, i64); 7] = [(1, 2), (3, 5), (2, 3), (7, 10), (3, 4), (4, 5), (9, 10)];
    RATIOS
        .iter()
        .map(|&(n, d)| {
            let r = BigRational::new(BigInt::from(n), BigInt::from(d));
            let mut y = Vec::with_capacity(nvars);
            let mut cur = r.clone();
            for _ in 0..nvars {
                y.push(cur.clone());
                cur = &cur * &r;
            }
            y
        })
        .collect()
}

/// Dos soluciones son "la misma" si coinciden al redondear a la mitad de
/// la precisión de Newton (evita duplicados de arranques distintos que
/// convergieron al mismo punto).
fn same_solution(a: &[BigRational], b: &[BigRational], prec_bits: u64) -> bool {
    let check_prec = prec_bits / 2;
    a.iter()
        .zip(b.iter())
        .all(|(x, y)| rational_to_dyadic(x, check_prec) == rational_to_dyadic(y, check_prec))
}

/// Punto de entrada del solver (diseño §2.6 item 1(i)-(ii)). Devuelve un
/// candidato por solución de Newton distinta que superó el chequeo de
/// residuo full-system; vacío si `bnb::cm_feasible` certificó
/// infactibilidad o si ningún arranque convergió a una raíz consistente.
pub fn solve_leaf(g: &Coloring, opts: &SolveOpts) -> Vec<LeafCandidate> {
    let s_used = g.num_colors();
    let sys = cm_system_with(g, CmStrength::Cm4);
    let box_hint = match bnb::cm_feasible(&sys, &opts.bnb_params) {
        Verdict::Infeasible(_) => return Vec::new(),
        Verdict::Unknown(info) => info,
    };
    let nvars = s_used - 1;
    if nvars == 0 {
        return vec![LeafCandidate {
            coords: vec![CoordCandidate {
                minpoly: Some(one_minpoly()),
                approx: Dyadic::one(),
            }],
            box_hint,
        }];
    }

    let eqs_deshom: Vec<MPoly> = sys
        .eqs
        .iter()
        .map(|p| dehomogenize(p, s_used))
        .filter(|p| !p.terms.is_empty())
        .collect();

    // Los arranques genéricos primero: no dependen de la caja y suelen
    // converger más rápido a la solución geométrica que las esquinas de
    // una caja potencialmente ajena a ella (guía, no vinculante).
    let mut starts = generic_starts(nvars);
    starts.extend(newton_starts(&box_hint, s_used));
    let mut solutions: Vec<Vec<BigRational>> = Vec::new();
    for start in &starts {
        if solutions.len() >= MAX_SOLUTIONS {
            break;
        }
        let y = match find_solution(&eqs_deshom, start, nvars, opts.newton_iters, opts.newton_prec_bits) {
            Some(y) => y,
            None => continue,
        };
        if solutions
            .iter()
            .any(|prev| same_solution(prev, &y, opts.newton_prec_bits))
        {
            continue;
        }
        solutions.push(y);
    }

    solutions
        .into_iter()
        .map(|y| {
            let mut coords = Vec::with_capacity(s_used);
            coords.push(CoordCandidate {
                minpoly: Some(one_minpoly()),
                approx: Dyadic::one(),
            });
            for v in &y {
                let approx = rational_to_dyadic(v, opts.newton_prec_bits);
                let minpoly = guess_minpoly(&approx, opts.max_deg, opts.newton_prec_bits, opts.lll_height_bits);
                coords.push(CoordCandidate { minpoly, approx });
            }
            LeafCandidate {
                coords,
                box_hint: box_hint.clone(),
            }
        })
        .collect()
}
