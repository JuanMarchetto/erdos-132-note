//! Secuencia de Sturm exacta, conteo de raíces reales y aislamiento en
//! intervalos diádicos disjuntos (contrato paso 3 §2.2; diseño
//! `phase-c-design.md` §2.6/§2.9, "resultantes + Sturm + char-poly").
//!
//! Todo sobre `IntPoly` (Z primitivo) y `Dyadic`/`DyInterval` (exacto).
//! Cero flotantes. La secuencia de Sturm se construye con pseudo-restos de
//! `IntPoly::pseudo_divrem` (evita el gcd racional), corrigiendo el signo
//! introducido por la potencia del líder — ver [`next_sturm_term`].
//!
//! `AlgError` es el tipo de error compartido del contrato §2.3; se define
//! ACÁ (provisional) porque `algnum/field.rs` (siguiente paso) todavía no
//! existe. Cuando se implemente `field.rs`, ese módulo debe REUSAR este
//! tipo (ya exportado plano por `algnum::mod`), no redefinirlo.

use super::poly::IntPoly;
use crate::dyadic::{Dyadic, DyInterval};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

// ---------- aritmética diádica auxiliar (exacta) ----------

/// `d / 2` — exacto: dividir un diádico por 2 es sólo bajar el exponente.
fn half(d: &Dyadic) -> Dyadic {
    Dyadic::new(d.mantissa().clone(), d.exp() - 1)
}

/// Punto medio EXACTO de `[lo, hi]` (diádico, no requiere `lo < hi`
/// estricto para el cálculo, sólo para el uso posterior).
fn midpoint(lo: &Dyadic, hi: &Dyadic) -> Dyadic {
    half(&lo.add(hi))
}

/// Valor racional exacto de un diádico `m·2^e`.
fn dyadic_to_rational(d: &Dyadic) -> BigRational {
    let m = d.mantissa().clone();
    let e = d.exp();
    if e >= 0 {
        BigRational::from(m * (BigInt::one() << e as usize))
    } else {
        BigRational::new(m, BigInt::one() << (-e) as usize)
    }
}

/// Errores de `algnum` (contrato §2.3). Placeholder de forma completa
/// definido acá hasta que exista `field.rs` (ver doc-comment del módulo).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AlgError {
    ZeroDivisor(IntPoly),
    NotSquarefree,
    BadRoot,
    Budget,
}

// ---------- secuencia de Sturm exacta (pseudo-restos con signo corregido) ----------

/// Siguiente término `P_{i+1} := -rem_exacto(prev, cur)` de la secuencia
/// de Sturm, calculado con `pseudo_divrem` (evita el gcd racional).
///
/// `pseudo_divrem` da `(q, r)` con `lc(cur)^e · prev = q·cur + r`
/// (`e = deg(prev) - deg(cur) + 1`, ver doc de `pseudo_divrem`). En un
/// punto `a` con `cur(a) = 0` esto da `r(a) = c·prev(a)` con
/// `c = lc(cur)^e`: para que el signo de `P_{i+1}` respete la propiedad
/// estructural de Sturm (`prev(a) = -P_{i+1}(a)` salvo escalar
/// POSITIVO — la que garantiza que un cruce por cero de `cur` no aporta
/// variación neta), hay que cancelar el signo de `c` antes de negar:
/// `P_{i+1} := -sign(c)·r`. `c` es negativo sólo si `lc(cur) < 0` y `e`
/// es impar.
fn next_sturm_term(prev: &IntPoly, cur: &IntPoly) -> IntPoly {
    let (_, r) = prev.pseudo_divrem(cur);
    if r.is_zero() {
        return r;
    }
    debug_assert!(prev.degree() >= cur.degree());
    let e = prev.degree() - cur.degree() + 1;
    let lc_cur = cur
        .coeffs
        .last()
        .expect("cur no es cero: pseudo_divrem lo exige");
    let c_negative = lc_cur.is_negative() && e % 2 == 1;
    if c_negative {
        r
    } else {
        r.neg()
    }
}

/// Secuencia de Sturm completa de `p` (que DEBE ser squarefree: la
/// secuencia termina en una constante no nula exactamente porque
/// `gcd(p, p') = 1`). `P_0 = p`, `P_1 = p'` (exacto, sin ambigüedad de
/// signo), `P_{i+1}` vía [`next_sturm_term`].
fn build_sturm_sequence(p: &IntPoly) -> Vec<IntPoly> {
    let mut seq = vec![p.clone()];
    if p.degree() == 0 {
        return seq;
    }
    seq.push(p.derivative());
    loop {
        let last = seq.last().expect("seq nunca vacía");
        if last.is_zero() || last.degree() == 0 {
            break;
        }
        let prev = &seq[seq.len() - 2];
        let next = next_sturm_term(prev, last);
        if next.is_zero() {
            // p no era squarefree (precondición violada): cortamos acá
            // en vez de colgarnos; el llamador es responsable.
            break;
        }
        seq.push(next);
    }
    seq
}

/// Número de variaciones de signo en una lista, ignorando ceros (los
/// ceros intermedios de una secuencia de Sturm no cuentan; ver
/// `next_sturm_term` — la propiedad estructural garantiza que los
/// vecinos de un cero son no nulos y de signo opuesto).
fn sign_variations(signs: &[i32]) -> usize {
    let mut count = 0;
    let mut last_nonzero: Option<i32> = None;
    for &s in signs {
        if s == 0 {
            continue;
        }
        if let Some(prev) = last_nonzero {
            if prev != s {
                count += 1;
            }
        }
        last_nonzero = Some(s);
    }
    count
}

/// `V(x)`: variaciones de signo de la secuencia de Sturm evaluada en `x`.
fn variations_at(seq: &[IntPoly], x: &Dyadic) -> usize {
    let signs: Vec<i32> = seq.iter().map(|t| t.eval_dyadic(x).sign()).collect();
    sign_variations(&signs)
}

/// Raíz real aislada: EXACTAMENTE una raíz de `poly` en el intervalo
/// abierto `(lo, hi)` (los extremos NUNCA son la raíz — ver invariantes).
///
/// Invariantes VERIFICADAS en [`RealRoot::new`] (error si fallan): `poly`
/// primitivo y squarefree; `poly(lo) != 0 != poly(hi)`; signos opuestos en
/// los extremos; conteo de Sturm en el semiabierto `(lo, hi]` = 1 (con
/// `poly(hi) != 0` la única raíz contada cae estrictamente en `(lo, hi)`).
#[derive(Debug, Clone)]
pub struct RealRoot {
    pub poly: IntPoly,
    pub interval: DyInterval,
}

impl RealRoot {
    /// Construye y valida TODOS los invariantes del contrato §2.2.
    pub fn new(poly: IntPoly, interval: DyInterval) -> Result<RealRoot, AlgError> {
        if poly.is_zero() || poly.primitive_part() != poly {
            return Err(AlgError::BadRoot);
        }
        if poly.squarefree_part() != poly {
            return Err(AlgError::BadRoot);
        }
        let lo = interval.lo();
        let hi = interval.hi();
        let s_lo = poly.eval_dyadic(lo).sign();
        let s_hi = poly.eval_dyadic(hi).sign();
        if s_lo == 0 || s_hi == 0 || s_lo == s_hi {
            return Err(AlgError::BadRoot);
        }
        if sturm_count(&poly, lo, hi) != 1 {
            return Err(AlgError::BadRoot);
        }
        Ok(RealRoot { poly, interval })
    }

    /// Bisección de precisión: reduce el ancho del intervalo en
    /// `extra_bits` pasos, preservando el invariante (signos exactos
    /// sobre diádicos; ver [`RealRoot::new`]).
    pub fn refine(&mut self, extra_bits: u32) {
        for _ in 0..extra_bits {
            self.bisect_once();
        }
    }

    /// Un paso de bisección: reemplaza `(lo,hi)` por la mitad que sigue
    /// conteniendo la raíz. Si el punto medio es EXACTAMENTE la raíz
    /// (racional), lo desplaza levemente hacia `hi` — cualquier punto
    /// estrictamente entre el punto medio original y `hi` es no-raíz,
    /// porque el invariante certifica una única raíz en `(lo,hi)` y ya la
    /// encontramos.
    fn bisect_once(&mut self) {
        let lo = self.interval.lo().clone();
        let hi = self.interval.hi().clone();
        let mut mid = midpoint(&lo, &hi);
        let mut s_mid = self.poly.eval_dyadic(&mid).sign();
        if s_mid == 0 {
            mid = mid.add(&half(&hi.sub(&mid)));
            s_mid = self.poly.eval_dyadic(&mid).sign();
            debug_assert_ne!(s_mid, 0, "punto perturbado no debería anular poly");
        }
        let s_lo = self.poly.eval_dyadic(&lo).sign();
        self.interval = if s_mid == s_lo {
            DyInterval::new(mid, hi)
        } else {
            DyInterval::new(lo, mid)
        };
    }

    /// Compara la raíz exacta contra un racional `q` (Ordering de `self`
    /// respecto de `q`). `self.poly` puede tener OTRAS raíces fuera de
    /// `self.interval` (p.ej. si vino de un polinomio squarefree con
    /// varias raíces): por eso el chequeo de igualdad exacta
    /// (`poly.eval_rational(q) == 0`) sólo es válido una vez que `q` cae
    /// DENTRO del intervalo que aísla justamente esta raíz — si `q` cae
    /// afuera, la comparación posicional contra `lo`/`hi` ya alcanza (el
    /// invariante de [`RealRoot::new`] certifica que la raíz de este
    /// intervalo está estrictamente entre `lo` e `hi`, y ninguno de los
    /// dos es raíz). No muta `self`: refina copias locales.
    pub fn cmp_rational(&self, q: &BigRational) -> std::cmp::Ordering {
        let mut lo = self.interval.lo().clone();
        let mut hi = self.interval.hi().clone();
        loop {
            let lo_r = dyadic_to_rational(&lo);
            let hi_r = dyadic_to_rational(&hi);
            if *q <= lo_r {
                return std::cmp::Ordering::Greater;
            }
            if *q >= hi_r {
                return std::cmp::Ordering::Less;
            }
            // acá lo < q < hi: si q es raíz de poly, sólo puede ser ÉSTA
            // (única raíz en (lo,hi), squarefree ⇒ ninguna otra coincide).
            if self.poly.eval_rational(q).is_zero() {
                return std::cmp::Ordering::Equal;
            }
            let mut mid = midpoint(&lo, &hi);
            let mut s_mid = self.poly.eval_dyadic(&mid).sign();
            if s_mid == 0 {
                mid = mid.add(&half(&hi.sub(&mid)));
                s_mid = self.poly.eval_dyadic(&mid).sign();
            }
            let s_lo = self.poly.eval_dyadic(&lo).sign();
            if s_mid == s_lo {
                lo = mid;
            } else {
                hi = mid;
            }
        }
    }
}

/// Conteo EXACTO (Sturm) de raíces reales de `p` (que debe ser squarefree)
/// en el intervalo semiabierto `(lo, hi]`. Precondición (no chequeada acá:
/// la fórmula clásica `V(lo) - V(hi)` no está definida si algún extremo
/// es raíz de `p` — [`RealRoot::new`] sí la chequea explícitamente):
/// `p(lo) != 0` y `p(hi) != 0`.
pub fn sturm_count(p: &IntPoly, lo: &Dyadic, hi: &Dyadic) -> usize {
    let seq = build_sturm_sequence(p);
    let v_lo = variations_at(&seq, lo);
    let v_hi = variations_at(&seq, hi);
    v_lo.saturating_sub(v_hi)
}

/// Cota de Cauchy, redondeada hacia afuera a una potencia de 2 EXACTA
/// (diádica): todas las raíces reales de `p` (primitivo, grado ≥ 1,
/// líder > 0) caen en `(-M, M)` con `M = 2^k`. Cota clásica
/// `|raíz| < 1 + max_{i<n} |a_i|/a_n`; usamos la variante más simple (y
/// más floja, pero exacta en enteros) `1 + (Σ_{i<n} |a_i|)/a_n ≥` la
/// clásica, así que `M` sigue siendo una cota (estricta) válida.
fn cauchy_bound_pow2(p: &IntPoly) -> Dyadic {
    let n = p.degree();
    let lc = &p.coeffs[n];
    debug_assert!(!lc.is_negative(), "primitivo: líder > 0");
    let sum_abs: BigInt = p.coeffs[..n].iter().map(|c| c.abs()).sum();
    let target = lc + &sum_abs;
    let mut k: i64 = 0;
    let mut pow = BigInt::one();
    while &pow * lc < target {
        pow *= 2;
        k += 1;
    }
    Dyadic::new(BigInt::one(), k)
}

/// Punto de corte seguro para partir `(lo, hi)`: el punto medio si no
/// anula `p`; si lo anula (raíz EXACTA en el medio), lo desplaza hacia
/// `hi` por el menor `eps` (potencia de 2, por bisección) tal que el
/// nuevo punto no anula `p` Y no hay ninguna otra raíz estrictamente
/// entre el medio original y el desplazado (`sturm_count == 0` ahí) — así
/// la raíz exacta queda del lado IZQUIERDO sin perderse ni duplicarse.
fn split_point(p: &IntPoly, lo: &Dyadic, hi: &Dyadic) -> Dyadic {
    let mid = midpoint(lo, hi);
    if p.eval_dyadic(&mid).sign() != 0 {
        return mid;
    }
    let mut eps = half(&hi.sub(&mid));
    loop {
        let cand = mid.add(&eps);
        if p.eval_dyadic(&cand).sign() != 0 && sturm_count(p, &mid, &cand) == 0 {
            return cand;
        }
        eps = half(&eps);
    }
}

/// Aísla recursivamente las `count` raíces de `sf` (squarefree) que caen
/// en `(lo, hi]`, con `p(lo) != 0`. Precondición mantenida en cada
/// llamada recursiva (ver [`split_point`]): el punto de corte nunca anula
/// `sf`, así que ambas mitades heredan extremos no nulos.
fn isolate_rec(sf: &IntPoly, lo: Dyadic, hi: Dyadic, count: usize, out: &mut Vec<RealRoot>) {
    if count == 0 {
        return;
    }
    if count == 1 {
        let root = RealRoot::new(sf.clone(), DyInterval::new(lo, hi))
            .expect("conteo de Sturm 1 con extremos no nulos ⇒ RealRoot válido");
        out.push(root);
        return;
    }
    let mid = split_point(sf, &lo, &hi);
    let left_count = sturm_count(sf, &lo, &mid);
    let right_count = count - left_count;
    if left_count > 0 {
        isolate_rec(sf, lo.clone(), mid.clone(), left_count, out);
    }
    if right_count > 0 {
        isolate_rec(sf, mid, hi, right_count, out);
    }
}

/// TODAS las raíces reales de `p` (reemplazado por su parte squarefree),
/// con intervalos diádicos disjuntos. Sturm exacto (secuencia en
/// `IntPoly` con pseudo-restos), cotas de Cauchy diádicas para la caja
/// inicial (contrato §2.2).
pub fn sturm_isolate(p: &IntPoly) -> Vec<RealRoot> {
    let sf = p.squarefree_part();
    if sf.is_zero() || sf.degree() == 0 {
        return Vec::new();
    }
    let bound = cauchy_bound_pow2(&sf);
    let lo = bound.neg();
    let hi = bound;
    let total = sturm_count(&sf, &lo, &hi);
    let mut out = Vec::new();
    isolate_rec(&sf, lo, hi, total, &mut out);
    out
}
