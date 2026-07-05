//! Cuerpo de números `Q[t]/(p)` anclado en una raíz real `α` (contrato
//! paso 3 §2.3). Paso actual: SÓLO la aritmética de cuerpo (suma, resta,
//! producto módulo `p`, potencias, inverso vía gcd extendido racional).
//! Signo/orden (`sign.rs`), LLL (`lll.rs`), torre cuadrática y los
//! puentes (`join`, `to_quadext`, `eval_cm_poly`, `minimal_polynomial`,
//! `descend_to_root_factor`, `project`) quedan para pasos siguientes —
//! esta pieza los deja sin implementar a propósito (no forman parte del
//! encargo de este paso).
//!
//! `AlgError` se reusa de [`super::sturm`] (no se redefine, ver su
//! doc-comment). Todo exacto: `BigRational` para los coeficientes del
//! representante, `IntPoly` (Z primitivo) para el minpoly.

use super::poly::IntPoly;
use super::sturm::{AlgError, RealRoot};
use crate::dyadic::DyInterval;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Zero};

// ---------- polinomios racionales auxiliares (ascendente, sin cola de
// ceros); sólo para uso interno de esta pieza (aritmética de cuerpo). No
// confundir con `IntPoly` (entero, contrato §2.1): acá los coeficientes
// son `BigRational` porque el reducido módulo `p` y el gcd extendido de
// la inversión viven en Q[t], no en Z[t]. ----------

fn rp_trim(v: &mut Vec<BigRational>) {
    while v.last().is_some_and(|c| c.is_zero()) {
        v.pop();
    }
}

fn rp_add(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
    let n = a.len().max(b.len());
    let mut v = vec![BigRational::zero(); n];
    for (i, c) in a.iter().enumerate() {
        v[i] += c;
    }
    for (i, c) in b.iter().enumerate() {
        v[i] += c;
    }
    rp_trim(&mut v);
    v
}

fn rp_scale(a: &[BigRational], k: &BigRational) -> Vec<BigRational> {
    if k.is_zero() {
        return Vec::new();
    }
    let mut v: Vec<BigRational> = a.iter().map(|c| c * k).collect();
    rp_trim(&mut v);
    v
}

fn rp_sub(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
    rp_add(a, &rp_scale(b, &-BigRational::one()))
}

fn rp_mul(a: &[BigRational], b: &[BigRational]) -> Vec<BigRational> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut v = vec![BigRational::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        if x.is_zero() {
            continue;
        }
        for (j, y) in b.iter().enumerate() {
            v[i + j] += x * y;
        }
    }
    rp_trim(&mut v);
    v
}

/// División EXACTA en Q[t]: `(q, r)` con `a = q*b + r`, `deg r < deg b`.
/// `b` debe ser no nulo (Q es cuerpo: nunca hace falta pseudo-división).
///
/// # Panics
/// Si `b` es el polinomio cero.
fn rp_divmod(a: &[BigRational], b: &[BigRational]) -> (Vec<BigRational>, Vec<BigRational>) {
    let mut b = b.to_vec();
    rp_trim(&mut b);
    assert!(!b.is_empty(), "división por el polinomio racional cero");
    let bdeg = b.len() - 1;
    let lc_b = b[bdeg].clone();
    let mut r = a.to_vec();
    rp_trim(&mut r);
    let mut q = vec![BigRational::zero(); r.len().saturating_sub(bdeg)];
    while r.len() > bdeg {
        let rdeg = r.len() - 1;
        let shift = rdeg - bdeg;
        let coef = &r[rdeg] / &lc_b;
        q[shift] = coef.clone();
        for (j, bc) in b.iter().enumerate() {
            r[shift + j] -= &coef * bc;
        }
        rp_trim(&mut r);
    }
    (q, r)
}

/// GCD extendido en Q[t] (Euclides, exacto): `(g, u, v)` con
/// `u*a + v*b = g`, `g` mónico (o vacío si `a = b = 0`).
fn rp_ext_gcd(
    a: &[BigRational],
    b: &[BigRational],
) -> (Vec<BigRational>, Vec<BigRational>, Vec<BigRational>) {
    let mut old_r = a.to_vec();
    rp_trim(&mut old_r);
    let mut r = b.to_vec();
    rp_trim(&mut r);
    let mut old_s = vec![BigRational::one()];
    let mut s: Vec<BigRational> = Vec::new();
    let mut old_t: Vec<BigRational> = Vec::new();
    let mut t = vec![BigRational::one()];
    while !r.is_empty() {
        let (q, rem) = rp_divmod(&old_r, &r);
        old_r = r;
        r = rem;
        let new_s = rp_sub(&old_s, &rp_mul(&q, &s));
        old_s = s;
        s = new_s;
        let new_t = rp_sub(&old_t, &rp_mul(&q, &t));
        old_t = t;
        t = new_t;
    }
    if !old_r.is_empty() {
        let lc = old_r.last().expect("no vacío").clone().recip();
        old_r = rp_scale(&old_r, &lc);
        old_s = rp_scale(&old_s, &lc);
        old_t = rp_scale(&old_t, &lc);
    }
    (old_r, old_s, old_t)
}

/// Convierte un polinomio racional a `IntPoly`: limpia denominadores
/// (mcm) y normaliza (primitivo, líder > 0 lo hace el llamador si hace
/// falta). El cero racional da `IntPoly::zero()`.
fn rational_poly_to_intpoly(v: &[BigRational]) -> IntPoly {
    if v.is_empty() {
        return IntPoly::zero();
    }
    let mut denom = BigInt::one();
    for c in v {
        denom = denom.lcm(c.denom());
    }
    let coeffs: Vec<BigInt> = v
        .iter()
        .map(|c| (c * BigRational::from(denom.clone())).to_integer())
        .collect();
    IntPoly::new(coeffs)
}

/// `Q[t]/(p)`, `p` primitivo, líder > 0, squarefree, grado ≥ 1, anclado
/// en la raíz real `α` aislada por `root`. La irreducibilidad NO es
/// invariante (contrato §2.3): con `p` squarefree la aritmética es exacta
/// aunque `p` factorice; ese caso lo maneja `inv` devolviendo
/// `AlgError::ZeroDivisor` (protocolo de pasos siguientes: `sign.rs` /
/// `descend_to_root_factor`, todavía no implementados acá).
#[derive(Debug, Clone)]
pub struct NumberField {
    minpoly: IntPoly,
    root: RealRoot,
}

/// Elemento de `Q[t]/(p)`: vector DENSO de racionales, `len ==
/// field.degree()`, SIEMPRE reducido módulo `p`. No conoce su cuerpo:
/// toda operación es un método de `NumberField` (mezclar cuerpos es bug
/// del llamador).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AlgNum {
    pub coeffs: Vec<BigRational>,
}

impl NumberField {
    /// Construye `Q[t]/(p)` anclado en la raíz real aislada por
    /// `root_hint`. Invariantes verificadas (contrato §2.3):
    /// `p` se normaliza a primitivo con líder > 0
    /// ([`IntPoly::primitive_part`]); grado ≥ 1 y squarefree
    /// (`gcd(p, p') constante`, si no ⇒ `Err(NotSquarefree)` — NO se
    /// toma `squarefree_part` en silencio, a diferencia del atajo
    /// permitido para el input de LLL); `root_hint` se estrecha hasta el
    /// invariante de `RealRoot` (o `Err(BadRoot)`).
    pub fn new(minpoly: IntPoly, root_hint: DyInterval) -> Result<Self, AlgError> {
        let p = minpoly.primitive_part();
        if p.degree() < 1 {
            return Err(AlgError::BadRoot);
        }
        let d = p.gcd(&p.derivative());
        if d.degree() != 0 {
            return Err(AlgError::NotSquarefree);
        }
        let root = RealRoot::new(p.clone(), root_hint)?;
        Ok(NumberField { minpoly: p, root })
    }

    /// `p = t`, `α = 0`: Q como caso uniforme de cuerpo de grado 1.
    pub fn rationals() -> Self {
        let p = IntPoly::from_i64(&[0, 1]); // t
        let interval = DyInterval::new(
            crate::dyadic::Dyadic::from_int(-1),
            crate::dyadic::Dyadic::from_int(1),
        );
        NumberField::new(p, interval).expect("Q[t]/(t) siempre válido")
    }

    pub fn degree(&self) -> usize {
        self.minpoly.degree()
    }

    pub fn minpoly(&self) -> &IntPoly {
        &self.minpoly
    }

    pub fn root_interval(&self) -> DyInterval {
        self.root.interval.clone()
    }

    pub fn refine_root(&mut self, extra_bits: u32) {
        self.root.refine(extra_bits);
    }

    /// Minpoly como `Vec de BigRational` ascendente (para reducir contra
    /// él en Q[t] con `rp_divmod`/`rp_ext_gcd`).
    fn minpoly_rat(&self) -> Vec<BigRational> {
        self.minpoly
            .coeffs
            .iter()
            .map(|c| BigRational::from(c.clone()))
            .collect()
    }

    /// Reduce un vector racional módulo el minpoly y lo rellena a
    /// longitud `degree()` (la representación densa del contrato).
    fn reduce_raw(&self, raw: Vec<BigRational>) -> AlgNum {
        let (_q, mut rem) = rp_divmod(&raw, &self.minpoly_rat());
        rem.resize(self.degree(), BigRational::zero());
        AlgNum { coeffs: rem }
    }

    /// `α`: el generador, residuo de `t` módulo `p`.
    pub fn gen(&self) -> AlgNum {
        self.reduce_raw(vec![BigRational::zero(), BigRational::one()])
    }

    pub fn from_rational(&self, q: BigRational) -> AlgNum {
        self.reduce_raw(vec![q])
    }

    pub fn add(&self, a: &AlgNum, b: &AlgNum) -> AlgNum {
        self.reduce_raw(rp_add(&a.coeffs, &b.coeffs))
    }

    pub fn sub(&self, a: &AlgNum, b: &AlgNum) -> AlgNum {
        self.reduce_raw(rp_sub(&a.coeffs, &b.coeffs))
    }

    pub fn neg(&self, a: &AlgNum) -> AlgNum {
        self.reduce_raw(rp_scale(&a.coeffs, &-BigRational::one()))
    }

    pub fn mul(&self, a: &AlgNum, b: &AlgNum) -> AlgNum {
        self.reduce_raw(rp_mul(&a.coeffs, &b.coeffs))
    }

    pub fn mul_rat(&self, a: &AlgNum, q: &BigRational) -> AlgNum {
        self.reduce_raw(rp_scale(&a.coeffs, q))
    }

    /// `a^exp` por cuadrados repetidos (`exp = 0` ⇒ `1`).
    pub fn pow(&self, a: &AlgNum, exp: u64) -> AlgNum {
        let mut result = self.from_rational(BigRational::one());
        let mut base = a.clone();
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                result = self.mul(&result, &base);
            }
            base = self.mul(&base, &base);
            e >>= 1;
        }
        result
    }

    /// Inverso vía gcd extendido racional de `a` (representante) y `p`.
    /// `Err(ZeroDivisor(g))` si el gcd no es trivial (factor propio de
    /// `p`, protocolo del contrato §2.3 para pasos siguientes). Pánico si
    /// `a` es el representante cero literal.
    pub fn inv(&self, a: &AlgNum) -> Result<AlgNum, AlgError> {
        assert!(
            a.coeffs.iter().any(|c| !c.is_zero()),
            "inv(0): representante cero literal (contrato §2.3)"
        );
        let (g, u, _v) = rp_ext_gcd(&a.coeffs, &self.minpoly_rat());
        if g.len() != 1 {
            // gcd(a, p) no trivial ⇒ p factoriza vía a: protocolo
            // ZeroDivisor del contrato (descend_to_root_factor, pasos
            // siguientes). g ya viene mónico de rp_ext_gcd.
            return Err(AlgError::ZeroDivisor(
                rational_poly_to_intpoly(&g).primitive_part(),
            ));
        }
        // g = [1]: u*a ≡ 1 (mod p).
        Ok(self.reduce_raw(u))
    }
}
