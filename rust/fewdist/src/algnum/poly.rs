//! Polinomio univariado DENSO sobre Z en forma entera primitiva
//! (contrato paso 3 §2.1). `IntPoly` NO reemplaza a `cm::Poly`
//! (multivariado disperso): es el tipo de los minpolys, resultantes
//! colapsadas y secuencias de Sturm, donde sólo importan raíces y signos
//! (invariantes a la escala). Los univariados sobre Q se representan
//! siempre por su asociado primitivo entero.
//!
//! Toda la aritmética es EXACTA (BigInt); la evaluación diádica reutiliza
//! `dyadic.rs` (sound, sin flotantes).

use crate::dyadic::Dyadic;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// Polinomio univariado denso sobre Z: `coeffs[k]` = coeficiente de `t^k`.
///
/// Invariantes: sin ceros de cola (`coeffs.last() != Some(0)`; el
/// polinomio cero es `coeffs == vec![]`). Cuando actúa de minpoly es
/// además primitivo (contenido 1) con coeficiente líder > 0 — eso lo
/// garantiza [`IntPoly::primitive_part`], no el constructor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntPoly {
    pub coeffs: Vec<BigInt>,
}

/// `base^exp` en BigInt (exp chico).
fn pow_bigint(base: &BigInt, exp: u32) -> BigInt {
    let mut r = BigInt::one();
    for _ in 0..exp {
        r *= base;
    }
    r
}

impl IntPoly {
    /// Construye desde coeficientes enteros (ascendentes) y normaliza
    /// (borra los ceros de cola).
    pub fn new(coeffs: Vec<BigInt>) -> IntPoly {
        let mut p = IntPoly { coeffs };
        p.trim();
        p
    }

    /// Construye desde `i64` (conveniencia de tests y literales chicos).
    pub fn from_i64(coeffs: &[i64]) -> IntPoly {
        IntPoly::new(coeffs.iter().map(|&c| BigInt::from(c)).collect())
    }

    /// El polinomio cero (`coeffs == []`).
    pub fn zero() -> IntPoly {
        IntPoly { coeffs: Vec::new() }
    }

    /// El polinomio constante `c` (grado 0, o cero si `c == 0`).
    pub fn constant(c: BigInt) -> IntPoly {
        IntPoly::new(vec![c])
    }

    fn trim(&mut self) {
        while self.coeffs.last().is_some_and(|c| c.is_zero()) {
            self.coeffs.pop();
        }
    }

    /// Grado: 0 para constantes y para el cero (convención del contrato).
    pub fn degree(&self) -> usize {
        self.coeffs.len().saturating_sub(1)
    }

    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    /// Coeficiente líder. Pánico si el polinomio es cero.
    fn leading(&self) -> &BigInt {
        self.coeffs.last().expect("el polinomio cero no tiene líder")
    }

    /// Evaluación EXACTA en un diádico (Horner). El cero evalúa a 0.
    pub fn eval_dyadic(&self, x: &Dyadic) -> Dyadic {
        let mut acc = Dyadic::zero();
        for c in self.coeffs.iter().rev() {
            acc = acc.mul(x).add(&Dyadic::new(c.clone(), 0));
        }
        acc
    }

    /// Evaluación EXACTA en un racional (Horner).
    pub fn eval_rational(&self, x: &BigRational) -> BigRational {
        let mut acc = BigRational::zero();
        for c in self.coeffs.iter().rev() {
            acc = acc * x + BigRational::from(c.clone());
        }
        acc
    }

    /// Derivada formal.
    pub fn derivative(&self) -> IntPoly {
        if self.coeffs.len() <= 1 {
            return IntPoly::zero();
        }
        let d = (1..self.coeffs.len())
            .map(|k| &self.coeffs[k] * BigInt::from(k))
            .collect();
        IntPoly::new(d)
    }

    /// Contenido: gcd (no negativo) de los coeficientes. 0 para el cero.
    pub fn content(&self) -> BigInt {
        let mut g = BigInt::zero();
        for c in &self.coeffs {
            g = g.gcd(c);
        }
        g
    }

    /// Parte primitiva: divide por el contenido y normaliza el signo para
    /// que el líder quede > 0. El cero se mapea a sí mismo.
    pub fn primitive_part(&self) -> IntPoly {
        if self.is_zero() {
            return IntPoly::zero();
        }
        let cont = self.content();
        let mut v: Vec<BigInt> = self.coeffs.iter().map(|c| c / &cont).collect();
        if v.last().expect("no vacío").is_negative() {
            for c in &mut v {
                *c = -&*c;
            }
        }
        IntPoly::new(v)
    }

    /// Multiplica todos los coeficientes por un entero.
    fn scale(&self, k: &BigInt) -> IntPoly {
        if k.is_zero() {
            return IntPoly::zero();
        }
        IntPoly::new(self.coeffs.iter().map(|c| c * k).collect())
    }

    pub fn neg(&self) -> IntPoly {
        IntPoly {
            coeffs: self.coeffs.iter().map(|c| -c).collect(),
        }
    }

    pub fn add(&self, o: &IntPoly) -> IntPoly {
        let n = self.coeffs.len().max(o.coeffs.len());
        let mut v = vec![BigInt::zero(); n];
        for (i, c) in self.coeffs.iter().enumerate() {
            v[i] += c;
        }
        for (i, c) in o.coeffs.iter().enumerate() {
            v[i] += c;
        }
        IntPoly::new(v)
    }

    pub fn sub(&self, o: &IntPoly) -> IntPoly {
        self.add(&o.neg())
    }

    pub fn mul(&self, o: &IntPoly) -> IntPoly {
        if self.is_zero() || o.is_zero() {
            return IntPoly::zero();
        }
        let mut v = vec![BigInt::zero(); self.coeffs.len() + o.coeffs.len() - 1];
        for (i, a) in self.coeffs.iter().enumerate() {
            if a.is_zero() {
                continue;
            }
            for (j, b) in o.coeffs.iter().enumerate() {
                v[i + j] += a * b;
            }
        }
        IntPoly::new(v)
    }

    /// Pseudo-división: devuelve `(q, r)` tales que
    /// `lc(g)^(deg self − deg g + 1) · self = q·g + r` con `deg r < deg g`
    /// (Cohen, alg. 3.1.2). Exacta en Z. Con `deg self < deg g` (o self
    /// cero) devuelve `(0, self)`.
    ///
    /// # Panics
    /// Si `g` es el polinomio cero.
    pub fn pseudo_divrem(&self, g: &IntPoly) -> (IntPoly, IntPoly) {
        assert!(!g.is_zero(), "pseudo-división por el polinomio cero");
        let n = g.degree();
        if self.is_zero() || self.degree() < n {
            return (IntPoly::zero(), self.clone());
        }
        let lc_g = g.leading().clone();
        let mut e = (self.degree() - n) as u32 + 1;
        let mut q = IntPoly::zero();
        let mut r = self.clone();
        while !r.is_zero() && r.degree() >= n {
            let shift = r.degree() - n;
            let mut s_coeffs = vec![BigInt::zero(); shift + 1];
            s_coeffs[shift] = r.leading().clone();
            let s = IntPoly::new(s_coeffs);
            q = q.scale(&lc_g).add(&s);
            r = r.scale(&lc_g).sub(&s.mul(g));
            e -= 1;
        }
        let factor = pow_bigint(&lc_g, e);
        (q.scale(&factor), r.scale(&factor))
    }

    /// División EXACTA: `Some(q)` con `q·g == self` si `g | self` en Z[t],
    /// `None` si no divide. Usada por [`IntPoly::squarefree_part`].
    ///
    /// # Panics
    /// Si `g` es el polinomio cero.
    pub fn exact_div(&self, g: &IntPoly) -> Option<IntPoly> {
        assert!(!g.is_zero(), "división exacta por el polinomio cero");
        if self.is_zero() {
            return Some(IntPoly::zero());
        }
        let (m, n) = (self.degree(), g.degree());
        if m < n {
            return None;
        }
        let lc_g = g.leading();
        let mut r = self.coeffs.clone();
        let mut q = vec![BigInt::zero(); m - n + 1];
        for i in (n..=m).rev() {
            if r[i].is_zero() {
                continue;
            }
            let (c, rem) = r[i].div_rem(lc_g);
            if !rem.is_zero() {
                return None;
            }
            for (j, gc) in g.coeffs.iter().enumerate() {
                r[i - n + j] -= &c * gc;
            }
            q[i - n] = c;
        }
        if r[..n].iter().any(|c| !c.is_zero()) {
            return None;
        }
        Some(IntPoly::new(q))
    }

    /// GCD PRIMITIVO (asociado entero del gcd mónico sobre Q): líder > 0,
    /// contenido 1. PRS primitivo con pseudo-restos (exacto, controla el
    /// swell reduciendo a primitivo en cada paso). `gcd(0, 0) = 0`.
    pub fn gcd(&self, o: &IntPoly) -> IntPoly {
        if self.is_zero() {
            return o.primitive_part();
        }
        if o.is_zero() {
            return self.primitive_part();
        }
        let mut a = self.primitive_part();
        let mut b = o.primitive_part();
        while !b.is_zero() {
            let (_, r) = a.pseudo_divrem(&b);
            a = b;
            b = if r.is_zero() { r } else { r.primitive_part() };
        }
        a.primitive_part()
    }

    /// Parte squarefree: `self / gcd(self, self')`, primitiva, líder > 0.
    /// Mismas raíces que `self`, todas simples. Constantes ≠ 0 → `1`.
    pub fn squarefree_part(&self) -> IntPoly {
        if self.is_zero() {
            return IntPoly::zero();
        }
        let p = self.primitive_part();
        let d = p.gcd(&p.derivative());
        let s = p
            .exact_div(&d)
            .expect("p/gcd(p,p') es exacto por el lema de Gauss");
        s.primitive_part()
    }
}
