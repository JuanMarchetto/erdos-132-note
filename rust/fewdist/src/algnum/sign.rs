//! Signo EXACTO, `is_zero`, orden total (`cmp`) y envoltura diádica
//! (`enclose`) de elementos de `Q(α)` (contrato paso 3 §2.4; diseño
//! `phase-c-design.md` §2.6). Cero flotantes: todos los veredictos salen
//! de Sturm sobre `IntPoly` y de evaluación por intervalos diádicos con
//! refinamiento del intervalo aislante de α.
//!
//! Estos métodos viven en un `impl NumberField` propio (Rust admite varios
//! bloques `impl` para un tipo del mismo crate); usan SÓLO la API pública
//! de [`super::field`] (`minpoly()`, `root_interval()`) porque los campos
//! de `NumberField` son privados de `field.rs`. Para refinar α se
//! reconstruye un [`RealRoot`] local (no muta el cuerpo; por eso
//! `NumberField` es `Clone`).
//!
//! **Algoritmo de `sign` (contrato §2.4, total y exacto):**
//! (i) representante literalmente cero ⇒ `0`;
//! (ii) `g = gcd(rep_primitivo, p)`: si `g` no es constante y α es raíz de
//! `g` (conteo de Sturm de `g` en el intervalo aislante = 1, válido porque
//! las raíces de `g ⊆ p` y el intervalo aísla α de todas las demás) ⇒ el
//! elemento es 0 (caso del minpoly REDUCIBLE) ⇒ `0`;
//! (iii) si no, `rep(α) ≠ 0`: se evalúa el representante entero sobre el
//! intervalo aislante con intervalos diádicos y se refina α hasta que la
//! envoltura excluya el 0 (termina porque `rep(α) ≠ 0`).

use super::field::{AlgNum, NumberField};
use super::poly::IntPoly;
use super::sturm::{sturm_count, RealRoot};
use crate::dyadic::{Dyadic, DyInterval};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Zero};

/// Bits de refinamiento por iteración del bucle de decisión de signo.
const REFINE_STEP: u32 = 12;

/// Representante entero primitivo de un `AlgNum` (limpia denominadores por
/// el mcm POSITIVO — no altera el signo del valor en α). El líder puede ser
/// negativo: NO se normaliza el signo (eso invertiría el valor). El cero
/// literal da `IntPoly::zero()`.
fn rep_intpoly(a: &AlgNum) -> IntPoly {
    let mut denom = BigInt::one();
    for c in &a.coeffs {
        denom = denom.lcm(c.denom());
    }
    let coeffs = a
        .coeffs
        .iter()
        .map(|c| (c * BigRational::from(denom.clone())).to_integer())
        .collect();
    IntPoly::new(coeffs)
}

/// Evaluación por intervalos diádicos de un `IntPoly` (coeficientes
/// enteros ⇒ cerrado y EXACTO salvo el ensanchamiento sound de
/// `round_out`) sobre `iv`, por Horner. `prec` acota la mantisa de los
/// endpoints (redondeo hacia afuera, siempre sound).
fn eval_intpoly_interval(p: &IntPoly, iv: &DyInterval, prec: u64) -> DyInterval {
    let mut acc = DyInterval::zero();
    for c in p.coeffs.iter().rev() {
        let cpt = DyInterval::point(Dyadic::new(c.clone(), 0));
        acc = acc.mul(iv).add(&cpt).round_out(prec);
    }
    acc
}

/// Redondeo de un racional `q` hacia `−∞` a un diádico de `prec` bits
/// fraccionarios: mayor `m·2^{−prec} ≤ q`.
fn rat_to_dyadic_floor(q: &BigRational, prec: u64) -> Dyadic {
    let scale = BigInt::one() << (prec as usize);
    let num = q.numer() * &scale;
    let m = num.div_floor(q.denom());
    Dyadic::new(m, -(prec as i64))
}

/// Redondeo de un racional `q` hacia `+∞` a un diádico de `prec` bits
/// fraccionarios: menor `m·2^{−prec} ≥ q`.
fn rat_to_dyadic_ceil(q: &BigRational, prec: u64) -> Dyadic {
    let scale = BigInt::one() << (prec as usize);
    let num = q.numer() * &scale;
    let m = num.div_ceil(q.denom());
    Dyadic::new(m, -(prec as i64))
}

/// Valor exacto de un diádico como racional.
fn dyadic_to_rational(d: &Dyadic) -> BigRational {
    let m = d.mantissa().clone();
    let e = d.exp();
    if e >= 0 {
        BigRational::from(m * (BigInt::one() << e as usize))
    } else {
        BigRational::new(m, BigInt::one() << (-e) as usize)
    }
}

impl NumberField {
    /// Signo EXACTO de `a` en α: `-1`, `0` o `+1` (contrato §2.4). Total y
    /// terminante (ver algoritmo en el doc del módulo).
    pub fn sign(&self, a: &AlgNum) -> i32 {
        // (i) representante literalmente cero.
        if a.coeffs.iter().all(|c| c.is_zero()) {
            return 0;
        }
        let repz = rep_intpoly(a);
        // (ii) α raíz de gcd(rep, p) ⇒ rep(α) = 0 (cuerpo reducible).
        let g = repz.gcd(self.minpoly());
        if g.degree() >= 1 {
            let iv = self.root_interval();
            if sturm_count(&g, iv.lo(), iv.hi()) == 1 {
                return 0;
            }
        }
        // (iii) rep(α) ≠ 0: evaluar por intervalos y refinar hasta excluir 0.
        let mut root = fresh_root(self);
        let mut prec = 64u64;
        loop {
            let ev = eval_intpoly_interval(&repz, &root.interval, prec);
            if ev.is_strictly_pos() {
                return 1;
            }
            if ev.is_strictly_neg() {
                return -1;
            }
            root.refine(REFINE_STEP);
            prec += REFINE_STEP as u64;
        }
    }

    /// `a = 0` en el cuerpo (equivale a `sign(a) == 0`).
    pub fn is_zero(&self, a: &AlgNum) -> bool {
        self.sign(a) == 0
    }

    /// Orden total: `sign(a − b)`.
    pub fn cmp(&self, a: &AlgNum, b: &AlgNum) -> std::cmp::Ordering {
        match self.sign(&self.sub(a, b)) {
            0 => std::cmp::Ordering::Equal,
            s if s > 0 => std::cmp::Ordering::Greater,
            _ => std::cmp::Ordering::Less,
        }
    }

    /// Envoltura diádica SOUND de `a(α)` a `prec_bits` bits fraccionarios:
    /// un `DyInterval` que contiene el valor exacto, de ancho ≲ 2^{−prec}.
    pub fn enclose(&self, a: &AlgNum, prec_bits: u64) -> DyInterval {
        if a.coeffs.iter().all(|c| c.is_zero()) {
            return DyInterval::zero();
        }
        // repz(t) = L·a(t) con L = mcm de los denominadores (> 0), así
        // que a(α) = repz(α)/L.
        let repz = rep_intpoly(a);
        let mut l = BigInt::one();
        for c in &a.coeffs {
            l = l.lcm(c.denom());
        }
        let mut root = fresh_root(self);
        root.refine((prec_bits as u32).saturating_add(16));
        let iz = eval_intpoly_interval(&repz, &root.interval, prec_bits + 32);
        let l_rat = BigRational::from(l);
        let lo_q = dyadic_to_rational(iz.lo()) / &l_rat;
        let hi_q = dyadic_to_rational(iz.hi()) / &l_rat;
        DyInterval::new(
            rat_to_dyadic_floor(&lo_q, prec_bits),
            rat_to_dyadic_ceil(&hi_q, prec_bits),
        )
    }
}

/// Reconstruye el `RealRoot` aislante de α desde la API pública del cuerpo
/// (minpoly primitivo squarefree + intervalo aislante), para refinar sin
/// mutar el cuerpo.
fn fresh_root(field: &NumberField) -> RealRoot {
    RealRoot::new(field.minpoly().clone(), field.root_interval())
        .expect("el intervalo del cuerpo aísla α (invariante de NumberField)")
}
