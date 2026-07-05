//! Adivinador de minpoly por LLL EXACTO racional (contrato paso 3 §2.6;
//! diseño `phase-c-design.md` §2.6, "guía numérica NO vinculante").
//!
//! Dado un diádico `approx` que aproxima una raíz real `α` con muchos bits
//! correctos, se busca una relación entera `c_0 + c_1·α + … + c_d·α^d ≈ 0`
//! con `d ≤ max_deg` y altura acotada, reduciendo el retículo entero
//! clásico escalado (columna extra `round(2^prec · α^i)`). El vector corto
//! da los coeficientes candidatos; se verifica de forma PRÁCTICA la
//! irreducibilidad (raíces racionales + factores de grado bajo) y, si el
//! candidato factoriza, se elige el factor que ANULA la aproximación.
//!
//! **Nada de esto es vinculante**: la salida es sólo el atajo de matching;
//! todo veredicto se decide después con la aritmética exacta de §2.3–§2.4
//! (Sturm / signo). Aun así, ACÁ tampoco hay flotantes: `approx` es un
//! `Dyadic` exacto, las potencias `α^i` y el escalado son diádicos exactos,
//! y la reducción LLL corre en `BigRational` (Gram–Schmidt racional,
//! condición de Lovász `δ = 3/4`).

use super::poly::IntPoly;
use crate::dyadic::Dyadic;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

// ---------- utilidades de redondeo / diádicos ----------

/// Entero más cercano a un racional (empates hacia `+∞`): `floor(r + 1/2)`.
fn round_nearest(r: &BigRational) -> BigInt {
    let two = BigInt::from(2);
    // floor(r + 1/2) = floor((2·numer + denom) / (2·denom))
    let num = r.numer() * &two + r.denom();
    let den = r.denom() * &two;
    num.div_floor(&den)
}

/// Entero más cercano a un diádico `m·2^e`.
fn round_dyadic_to_int(d: &Dyadic) -> BigInt {
    let e = d.exp();
    let m = d.mantissa().clone();
    if e >= 0 {
        m << e as usize
    } else {
        // round(m / 2^{-e}) con empates hacia +∞ = floor((m + 2^{-e-1})/2^{-e})
        let shift = (-e) as usize;
        let half = BigInt::one() << (shift - 1);
        (m + half) >> shift
    }
}

/// Valor absoluto de un diádico (mantisa no negativa).
fn dyadic_abs(d: &Dyadic) -> Dyadic {
    Dyadic::new(d.mantissa().abs(), d.exp())
}

// ---------- LLL exacto racional ----------

/// Producto interno racional de dos vectores racionales.
fn dot_rat(a: &[BigRational], b: &[BigRational]) -> BigRational {
    let mut s = BigRational::zero();
    for (x, y) in a.iter().zip(b.iter()) {
        s += x * y;
    }
    s
}

/// Gram–Schmidt racional de una base entera `b` (filas): devuelve la matriz
/// triangular `μ[i][j]` (`j < i`; el resto se rellena con ceros y `μ[i][i]`
/// queda en 1 por convención de la reducción) y las normas
/// `B[i] = ‖b*_i‖²`. Exacto (todo en `BigRational`).
fn gram_schmidt(b: &[Vec<BigInt>]) -> (Vec<Vec<BigRational>>, Vec<BigRational>) {
    let n = b.len();
    let brat: Vec<Vec<BigRational>> = b
        .iter()
        .map(|row| row.iter().map(|c| BigRational::from(c.clone())).collect())
        .collect();
    let mut bstar: Vec<Vec<BigRational>> = Vec::with_capacity(n);
    let mut mu = vec![vec![BigRational::zero(); n]; n];
    let mut bnorm = vec![BigRational::zero(); n];
    for i in 0..n {
        let mut v = brat[i].clone();
        for j in 0..i {
            if bnorm[j].is_zero() {
                continue;
            }
            let m = dot_rat(&brat[i], &bstar[j]) / &bnorm[j];
            for (t, vc) in v.iter_mut().enumerate() {
                *vc -= &m * &bstar[j][t];
            }
            mu[i][j] = m;
        }
        mu[i][i] = BigRational::one();
        bnorm[i] = dot_rat(&v, &v);
        bstar.push(v);
    }
    (mu, bnorm)
}

/// Reduce en sitio la base entera `b` (LLL clásico, `δ = 3/4`): tras la
/// llamada la base es LLL-reducida (`b[0]` es un vector corto). Exacto:
/// Gram–Schmidt en `BigRational`, condición de Lovász exacta. La reducción
/// por tamaño actualiza `μ` incrementalmente (no cambia `b*` ni `B`); tras
/// cada intercambio se recomputa el Gram–Schmidt completo (base ≤ 20, coste
/// despreciable frente a la garantía de correctitud).
fn lll_reduce(b: &mut [Vec<BigInt>]) {
    let n = b.len();
    if n < 2 {
        return;
    }
    let m = b[0].len();
    let delta = BigRational::new(BigInt::from(3), BigInt::from(4));
    let half = BigRational::new(BigInt::one(), BigInt::from(2));
    let (mut mu, mut bnorm) = gram_schmidt(b);
    let mut k = 1;
    while k < n {
        // reducción por tamaño de b[k] contra b[k-1], …, b[0].
        for j in (0..k).rev() {
            if mu[k][j].abs() > half {
                let q = round_nearest(&mu[k][j]);
                if !q.is_zero() {
                    let bj = b[j].clone();
                    for t in 0..m {
                        b[k][t] -= &q * &bj[t];
                    }
                    let qr = BigRational::from(q);
                    let mu_j: Vec<BigRational> = mu[j][..=j].to_vec();
                    for (i, mji) in mu_j.iter().enumerate() {
                        mu[k][i] -= &qr * mji;
                    }
                }
            }
        }
        // condición de Lovász: B[k] ≥ (δ − μ[k][k-1]²)·B[k-1].
        let lhs = &bnorm[k];
        let rhs = (&delta - &mu[k][k - 1] * &mu[k][k - 1]) * &bnorm[k - 1];
        if *lhs >= rhs {
            k += 1;
        } else {
            b.swap(k, k - 1);
            let g = gram_schmidt(b);
            mu = g.0;
            bnorm = g.1;
            k = (k - 1).max(1);
        }
    }
}

// ---------- selección de factor / irreducibilidad práctica ----------

/// Cota de magnitud para la enumeración de divisores (raíces racionales).
/// Por encima de esto se omite la búsqueda (el minpoly verdadero de grado
/// ≥ 2 no tiene raíces racionales; sólo evita el blowup con candidatos de
/// altura grande).
const DIVISOR_CAP: u64 = 1 << 20;

/// Divisores POSITIVOS de `|n|` (n ≠ 0), por división de prueba. `n` chico
/// (acotado por [`DIVISOR_CAP`] en el llamador).
fn positive_divisors(n: &BigInt) -> Vec<BigInt> {
    let n = n.abs();
    let mut out = Vec::new();
    let mut d = BigInt::one();
    while &d * &d <= n {
        if (&n % &d).is_zero() {
            out.push(d.clone());
            let other = &n / &d;
            if other != d {
                out.push(other);
            }
        }
        d += 1;
    }
    out
}

/// Extrae UN factor lineal racional de `p` (primitivo, grado ≥ 1) si existe:
/// devuelve `(factor_lineal_primitivo, cociente)` con
/// `p = factor · cociente` en Z[t] (salvo escala). `None` si no hay raíz
/// racional o si los extremos exceden [`DIVISOR_CAP`].
fn extract_rational_root(p: &IntPoly) -> Option<(IntPoly, IntPoly)> {
    let n = p.degree();
    if n == 0 {
        return None;
    }
    let a0 = &p.coeffs[0];
    let an = &p.coeffs[n];
    // raíz 0: factor t = [0, 1].
    if a0.is_zero() {
        let lin = IntPoly::from_i64(&[0, 1]);
        let quo = p.exact_div(&lin)?;
        return Some((lin, quo));
    }
    if a0.abs() > BigInt::from(DIVISOR_CAP) || an.abs() > BigInt::from(DIVISOR_CAP) {
        return None;
    }
    let ps = positive_divisors(a0);
    let qs = positive_divisors(an);
    for pd in &ps {
        for qd in &qs {
            for sign in [BigInt::one(), -BigInt::one()] {
                // raíz candidata r = sign·pd/qd.
                let num = &sign * pd;
                let root = BigRational::new(num.clone(), qd.clone());
                if !p.eval_rational(&root).is_zero() {
                    continue;
                }
                // factor (qd·t − num), primitivo.
                let lin = IntPoly::new(vec![-num.clone(), qd.clone()]).primitive_part();
                if let Some(quo) = p.exact_div(&lin) {
                    return Some((lin, quo));
                }
            }
        }
    }
    None
}

/// Todas las raíces racionales de `p` (sobre su parte squarefree), como
/// `BigRational` reducidos, verificadas EXACTO (`eval_rational == 0`).
/// Vacío si `p` no tiene raíces racionales (o los extremos exceden
/// [`DIVISOR_CAP`]). Load-bearing: se usa para construir el cuerpo GENUINO
/// (`Q`, factor lineal) de cada raíz racional de un resultante REDUCIBLE,
/// evitando el `ZeroDivisor` de `Q[t]/(p)` con `p` reducible (elim §2.6).
pub fn rational_roots(p: &IntPoly) -> Vec<BigRational> {
    let mut rem = p.squarefree_part();
    let mut out = Vec::new();
    while rem.degree() >= 1 {
        match extract_rational_root(&rem) {
            Some((lin, quo)) => {
                // lin = qd·t − num (primitivo) ⇒ raíz = num/qd = −lin[0]/lin[1].
                let r = -BigRational::new(lin.coeffs[0].clone(), lin.coeffs[1].clone());
                out.push(r);
                rem = quo.primitive_part();
            }
            None => break,
        }
    }
    out
}

/// Irreducibilidad PRÁCTICA (contrato §2.6): parte squarefree, extrae
/// raíces racionales y factores de grado bajo, y devuelve el factor
/// primitivo que MEJOR anula `approx` (menor `|f(approx)|` diádico). Si el
/// polinomio ya es irreducible/no factoriza, se devuelve él mismo.
pub fn select_factor(p: &IntPoly, approx: &Dyadic) -> IntPoly {
    let sf = p.squarefree_part();
    if sf.degree() == 0 {
        return sf;
    }
    // factorización parcial: raíces racionales + cofactor restante.
    let mut factors: Vec<IntPoly> = Vec::new();
    let mut rem = sf.clone();
    while rem.degree() >= 1 {
        match extract_rational_root(&rem) {
            Some((lin, quo)) => {
                factors.push(lin);
                rem = quo.primitive_part();
            }
            None => break,
        }
    }
    if rem.degree() >= 1 {
        factors.push(rem.primitive_part());
    }
    if factors.is_empty() {
        return sf;
    }
    // elige el factor cuyo valor en approx está más cerca de 0.
    let mut best = factors[0].clone();
    let mut best_abs = dyadic_abs(&best.eval_dyadic(approx));
    for f in &factors[1..] {
        let v = dyadic_abs(&f.eval_dyadic(approx));
        if v < best_abs {
            best_abs = v;
            best = f.clone();
        }
    }
    best.primitive_part()
}

// ---------- API pública ----------

/// Refina una aproximación diádica y busca una relación entera con LLL
/// EXACTO de grado ≤ `max_deg` y altura ≤ `2^height_bits`. Devuelve un
/// candidato primitivo o `None`. La salida JAMÁS se usa sin la
/// verificación exacta de §4 (es sólo el atajo de matching).
pub fn guess_minpoly(
    approx: &Dyadic,
    max_deg: usize,
    prec_bits: u64,
    height_bits: u64,
) -> Option<IntPoly> {
    if max_deg == 0 {
        return None;
    }
    let rows = max_deg + 1;
    let width = rows + 1; // bloque identidad (rows) + columna de escala.

    // potencias diádicas exactas α^0 … α^max_deg.
    let mut powers: Vec<Dyadic> = Vec::with_capacity(rows);
    let mut cur = Dyadic::one();
    for _ in 0..rows {
        powers.push(cur.clone());
        cur = cur.mul(approx);
    }
    // K = 2^prec_bits (escala de la columna de relación).
    let scale = Dyadic::new(BigInt::one(), prec_bits as i64);

    // base del retículo: fila i = e_i ⊕ round(K·α^i).
    let mut basis: Vec<Vec<BigInt>> = Vec::with_capacity(rows);
    for (i, pw) in powers.iter().enumerate() {
        let mut row = vec![BigInt::zero(); width];
        row[i] = BigInt::one();
        row[rows] = round_dyadic_to_int(&scale.mul(pw));
        basis.push(row);
    }

    lll_reduce(&mut basis);

    // umbral de aceptación: |candidato(approx)| < 2^{−prec_bits/2}.
    let half_prec = (prec_bits / 2) as i64;
    let threshold = Dyadic::new(BigInt::one(), -half_prec);
    let height_cap = BigInt::one() << (height_bits as usize);

    // Entre los vectores reducidos cuya parte polinómica ANULA la
    // aproximación (|·(approx)| < umbral), se elige el de MENOR grado
    // (= el minpoly; cualquier otro anulador tiene grado ≥ el del minpoly),
    // con la norma de coeficientes como desempate. Elegir por mínimo
    // `|eval|` sería incorrecto: los MÚLTIPLOS del minpoly anulan igual o
    // "mejor" numéricamente.
    let mut best: Option<(usize, BigInt, IntPoly)> = None;
    for row in &basis {
        let poly = IntPoly::new(row[..rows].to_vec());
        if poly.is_zero() {
            continue;
        }
        if poly.coeffs.iter().any(|c| c.abs() > height_cap) {
            continue;
        }
        let val = dyadic_abs(&poly.eval_dyadic(approx));
        if val >= threshold {
            continue;
        }
        let deg = poly.degree();
        let norm: BigInt = poly.coeffs.iter().map(|c| c * c).sum();
        let better = match &best {
            None => true,
            Some((bd, bn, _)) => deg < *bd || (deg == *bd && norm < *bn),
        };
        if better {
            best = Some((deg, norm, poly));
        }
    }

    let (_, _, poly) = best?;
    Some(select_factor(&poly, approx))
}
