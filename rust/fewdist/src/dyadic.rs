//! Intervalos diádicos exactos (diseño §2.5, módulo `dyadic`).
//!
//! Un **diádico** es `m · 2^e` con `m ∈ Z` (BigInt) y `e ∈ i64`. Los
//! diádicos forman un anillo: suma, resta y producto son EXACTOS (sin
//! redondeo). El "redondeo hacia afuera" del diseño existe como
//! operación opcional ([`Dyadic::round_down`] / [`Dyadic::round_up`],
//! [`DyInterval::round_out`]) para limitar el tamaño de mantisa en
//! corridas profundas; nunca es necesario para la correctitud, solo
//! ensancha intervalos (sound).
//!
//! Este módulo es la aritmética de REFERENCIA del filtro E3: el
//! verificador de certificados de `bnb` evalúa acá (independiente del
//! camino rápido `i128` de la búsqueda). Sin flotantes en ningún camino
//! de decisión (regla del workspace).

use num_bigint::BigInt;
use num_traits::{Signed, Zero};

/// Número diádico `m · 2^e`, normalizado (`m` impar, o `m = 0 ∧ e = 0`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Dyadic {
    m: BigInt,
    e: i64,
}

impl Dyadic {
    /// Construye `m · 2^e` (normaliza).
    pub fn new(m: BigInt, e: i64) -> Self {
        let mut d = Dyadic { m, e };
        d.normalize();
        d
    }

    fn normalize(&mut self) {
        if self.m.is_zero() {
            self.e = 0;
        } else if let Some(tz) = self.m.trailing_zeros() {
            if tz > 0 {
                self.m >>= tz;
                self.e += tz as i64;
            }
        }
    }

    pub fn zero() -> Self {
        Dyadic {
            m: BigInt::zero(),
            e: 0,
        }
    }

    pub fn one() -> Self {
        Dyadic {
            m: BigInt::from(1),
            e: 0,
        }
    }

    pub fn from_int(k: i64) -> Self {
        Dyadic::new(BigInt::from(k), 0)
    }

    /// `k / 2^d` (endpoint típico de caja del B&B).
    pub fn from_ratio_pow2(k: i64, d: u32) -> Self {
        Dyadic::new(BigInt::from(k), -(d as i64))
    }

    pub fn mantissa(&self) -> &BigInt {
        &self.m
    }

    pub fn exp(&self) -> i64 {
        self.e
    }

    pub fn is_zero(&self) -> bool {
        self.m.is_zero()
    }

    /// Signo: -1, 0, +1.
    pub fn sign(&self) -> i32 {
        if self.m.is_zero() {
            0
        } else if self.m.is_negative() {
            -1
        } else {
            1
        }
    }

    /// Mantisas alineadas al exponente común `min(e_a, e_b)`.
    fn aligned(a: &Dyadic, b: &Dyadic) -> (BigInt, BigInt, i64) {
        let e = a.e.min(b.e);
        let ma = &a.m << u64::try_from(a.e - e).expect("gap de exponentes");
        let mb = &b.m << u64::try_from(b.e - e).expect("gap de exponentes");
        (ma, mb, e)
    }

    pub fn add(&self, other: &Dyadic) -> Dyadic {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        let (ma, mb, e) = Dyadic::aligned(self, other);
        Dyadic::new(ma + mb, e)
    }

    pub fn sub(&self, other: &Dyadic) -> Dyadic {
        self.add(&other.neg())
    }

    pub fn neg(&self) -> Dyadic {
        Dyadic {
            m: -&self.m,
            e: if self.m.is_zero() { 0 } else { self.e },
        }
    }

    pub fn mul(&self, other: &Dyadic) -> Dyadic {
        if self.is_zero() || other.is_zero() {
            return Dyadic::zero();
        }
        // producto de impares es impar: ya normalizado
        Dyadic {
            m: &self.m * &other.m,
            e: self.e + other.e,
        }
    }

    pub fn mul_int(&self, k: i64) -> Dyadic {
        Dyadic::new(&self.m * k, self.e)
    }

    /// Bits de la mantisa (0 para el cero).
    pub fn mantissa_bits(&self) -> u64 {
        self.m.bits()
    }

    /// Redondeo hacia −∞ a `prec` bits de mantisa (sound para lo de un
    /// intervalo). Si ya entra, devuelve el valor exacto.
    pub fn round_down(&self, prec: u64) -> Dyadic {
        let bits = self.m.bits();
        if bits <= prec {
            return self.clone();
        }
        let drop = bits - prec;
        // shift aritmético de BigInt trunca hacia −∞ (piso), justo lo
        // que necesita el endpoint inferior
        Dyadic::new(&self.m >> drop, self.e + drop as i64)
    }

    /// Redondeo hacia +∞ a `prec` bits de mantisa (sound para hi).
    pub fn round_up(&self, prec: u64) -> Dyadic {
        let bits = self.m.bits();
        if bits <= prec {
            return self.clone();
        }
        let drop = bits - prec;
        let shifted = &self.m >> drop;
        let back = &shifted << drop;
        let m = if back == self.m { shifted } else { shifted + 1 };
        Dyadic::new(m, self.e + drop as i64)
    }
}

impl PartialOrd for Dyadic {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Dyadic {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self.sign(), other.sign()) {
            (a, b) if a != b => a.cmp(&b),
            (0, 0) => std::cmp::Ordering::Equal,
            _ => {
                let (ma, mb, _) = Dyadic::aligned(self, other);
                ma.cmp(&mb)
            }
        }
    }
}

impl std::fmt::Display for Dyadic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}*2^{}", self.m, self.e)
    }
}

/// Intervalo cerrado `[lo, hi]` de diádicos, `lo ≤ hi`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DyInterval {
    lo: Dyadic,
    hi: Dyadic,
}

impl DyInterval {
    pub fn new(lo: Dyadic, hi: Dyadic) -> Self {
        assert!(lo <= hi, "intervalo invertido: {lo} > {hi}");
        DyInterval { lo, hi }
    }

    pub fn point(d: Dyadic) -> Self {
        DyInterval {
            lo: d.clone(),
            hi: d,
        }
    }

    pub fn zero() -> Self {
        DyInterval::point(Dyadic::zero())
    }

    pub fn lo(&self) -> &Dyadic {
        &self.lo
    }

    pub fn hi(&self) -> &Dyadic {
        &self.hi
    }

    pub fn add(&self, other: &DyInterval) -> DyInterval {
        DyInterval {
            lo: self.lo.add(&other.lo),
            hi: self.hi.add(&other.hi),
        }
    }

    pub fn neg(&self) -> DyInterval {
        DyInterval {
            lo: self.hi.neg(),
            hi: self.lo.neg(),
        }
    }

    pub fn sub(&self, other: &DyInterval) -> DyInterval {
        self.add(&other.neg())
    }

    /// Producto general (min/max de los 4 productos de endpoints).
    pub fn mul(&self, other: &DyInterval) -> DyInterval {
        let ll = self.lo.mul(&other.lo);
        let lh = self.lo.mul(&other.hi);
        let hl = self.hi.mul(&other.lo);
        let hh = self.hi.mul(&other.hi);
        let mut lo = ll.clone();
        let mut hi = ll;
        for x in [lh, hl, hh] {
            if x < lo {
                lo = x;
            } else if x > hi {
                hi = x;
            }
        }
        DyInterval { lo, hi }
    }

    /// Escala por un entero (el signo invierte el intervalo).
    pub fn mul_int(&self, k: i64) -> DyInterval {
        if k >= 0 {
            DyInterval {
                lo: self.lo.mul_int(k),
                hi: self.hi.mul_int(k),
            }
        } else {
            DyInterval {
                lo: self.hi.mul_int(k),
                hi: self.lo.mul_int(k),
            }
        }
    }

    /// `[lo^k, hi^k]` para intervalos con `lo ≥ 0` (monótono).
    ///
    /// # Panics
    /// Si `lo < 0`.
    pub fn pow_nonneg(&self, k: u8) -> DyInterval {
        assert!(self.lo.sign() >= 0, "pow_nonneg con lo < 0");
        let mut lo = Dyadic::one();
        let mut hi = Dyadic::one();
        for _ in 0..k {
            lo = lo.mul(&self.lo);
            hi = hi.mul(&self.hi);
        }
        DyInterval { lo, hi }
    }

    pub fn contains_zero(&self) -> bool {
        self.lo.sign() <= 0 && self.hi.sign() >= 0
    }

    pub fn is_strictly_pos(&self) -> bool {
        self.lo.sign() > 0
    }

    pub fn is_strictly_neg(&self) -> bool {
        self.hi.sign() < 0
    }

    /// Redondeo hacia afuera de ambos endpoints a `prec` bits (sound:
    /// solo ensancha).
    pub fn round_out(&self, prec: u64) -> DyInterval {
        DyInterval {
            lo: self.lo.round_down(prec),
            hi: self.hi.round_up(prec),
        }
    }
}
