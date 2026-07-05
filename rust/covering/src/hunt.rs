//! Búsqueda adversarial de instancias con f grande para n = 4 (Erdős #708).
//!
//! Molde ES59 (ver `/home/marche/erdos/708/math/definition.md` §5):
//! - Teorema I: los triples malos coprimos son exactamente {uv, uw, vw}
//!   con u < v < w < 2u primos (ventana dyádica).
//! - Teorema IV: triple malo + múltiplos de w → f = k+1 (n=4 da f=5).
//! - §9 (construcción (2−o(1))n): TODOS los pᵢpⱼ con i ≤ j — incluye
//!   cuadrados. Sus 4-subconjuntos son la familia "pool" de acá.
//!
//! Mecanismo adversarial (tres perillas independientes, §5.4):
//! 1. COLISIÓN: alinear los múltiplos cruzados en un único slot
//!    (ancla c ≡ 0 mod producto de ≥ 2 primos).
//! 2. TOPE de valuación por elemento (capado por el target).
//! 3. EXPULSIÓN de potencias altas fuera de la ventana (dodging: el
//!    barrido denso de las m ventanas que contienen el ancla lo explora
//!    exhaustivamente — 77² = 5929 quedó fuera de [5935, 6077] así).
//!
//! Todo determinista y con aritmética exacta.

use crate::instance::Instance;
use crate::solver::min_cover_bounded;
use std::collections::HashSet;

/// Candidato A de la campaña, con su etiqueta de familia y primos base.
#[derive(Debug, Clone)]
pub struct Candidate {
    /// A ordenado, elementos distintos.
    pub a: Vec<u64>,
    /// Etiqueta de la familia generadora.
    pub family: String,
    /// Primos estructurales de la construcción.
    pub primes: Vec<u64>,
}

/// Resultado de evaluar una instancia contra una cota de tamaño.
#[derive(Debug, Clone)]
pub enum Verdict {
    /// f(A, x) exacto (≤ la cota pedida), con testigo B.
    Exact { f: usize, witness: Vec<u128> },
    /// No hay cubrimiento de tamaño ≤ cota (f > cota, o infactible).
    ExceedsBound,
}

/// ¿Es primo? División de prueba (los primos de la campaña son chicos).
fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2u64;
    while d * d <= n {
        if n.is_multiple_of(d) {
            return false;
        }
        d += 1;
    }
    true
}

/// Primos en el rango cerrado `[lo, hi]`.
pub fn primes_in(lo: u64, hi: u64) -> Vec<u64> {
    (lo.max(2)..=hi).filter(|&n| is_prime(n)).collect()
}

/// Combinaciones de tamaño `k` de `items`, en orden lexicográfico de índices.
fn combos<T: Clone>(items: &[T], k: usize) -> Vec<Vec<T>> {
    let n = items.len();
    let mut out = Vec::new();
    if k > n {
        return out;
    }
    let mut idx: Vec<usize> = (0..k).collect();
    loop {
        out.push(idx.iter().map(|&i| items[i].clone()).collect());
        // siguiente combinación
        let mut i = k;
        loop {
            if i == 0 {
                return out;
            }
            i -= 1;
            if idx[i] != i + n - k {
                break;
            }
            if i == 0 {
                return out;
            }
        }
        idx[i] += 1;
        for j in i + 1..k {
            idx[j] = idx[j - 1] + 1;
        }
    }
}

/// Tuplas de `k` primos p₁ < ⋯ < p_k con p_k < 2p₁ (ventana dyádica),
/// con p₁ recorriendo los primos de `[u_min, u_max]`.
pub fn dyadic_prime_tuples(k: usize, u_min: u64, u_max: u64) -> Vec<Vec<u64>> {
    assert!(k >= 2);
    let mut out = Vec::new();
    for u in primes_in(u_min, u_max) {
        let window = primes_in(u + 1, 2 * u - 1);
        for rest in combos(&window, k - 1) {
            let mut t = Vec::with_capacity(k);
            t.push(u);
            t.extend(rest);
            out.push(t);
        }
    }
    out
}

/// Cuartetos de semiprimos sobre `primes`: todos los 4-subconjuntos del
/// pool {pᵢpⱼ : i ≤ j} (incluye cuadrados — la familia F1 de ES59 §9).
pub fn family_semiprime_quartets(primes: &[u64]) -> Vec<Candidate> {
    let mut pool: Vec<u64> = Vec::new();
    for i in 0..primes.len() {
        for j in i..primes.len() {
            pool.push(primes[i] * primes[j]);
        }
    }
    pool.sort_unstable();
    pool.dedup();
    combos(&pool, 4)
        .into_iter()
        .map(|a| Candidate {
            a,
            family: format!("semiprime_pool{}", primes.len()),
            primes: primes.to_vec(),
        })
        .collect()
}

/// Triple malo ES59 {uv, uw, vw} + cuarto elemento d diseñado para
/// colisionar: múltiplos de u, v o w hasta vw (Thm IV usa d = w), y
/// variantes con exponentes uᵃvᵇwᶜ ≤ vw con a+b+c ≥ 2.
pub fn family_bad_triple_plus_one(u: u64, v: u64, w: u64) -> Vec<Candidate> {
    let (uv, uw, vw) = (u * v, u * w, v * w);
    let base = [uv, uw, vw];
    let mut ds: Vec<u64> = Vec::new();
    let mut seen: HashSet<u64> = base.iter().copied().collect();

    // múltiplos compartidos de cada primo estructural
    for p in [u, v, w] {
        let mut m = p;
        while m <= vw {
            if seen.insert(m) {
                ds.push(m);
            }
            m += p;
        }
    }
    // variantes con exponentes: u^a v^b w^c ≤ vw, a+b+c ≥ 2
    let mut pu = 1u64;
    let mut a = 0u32;
    while pu <= vw {
        let mut pv = 1u64;
        let mut b = 0u32;
        while pu.saturating_mul(pv) <= vw {
            let mut pw = 1u64;
            let mut c = 0u32;
            while pu.saturating_mul(pv).saturating_mul(pw) <= vw {
                if a + b + c >= 2 {
                    let val = pu * pv * pw;
                    if val >= 2 && seen.insert(val) {
                        ds.push(val);
                    }
                }
                pw = pw.saturating_mul(w);
                c += 1;
            }
            pv = pv.saturating_mul(v);
            b += 1;
        }
        pu = pu.saturating_mul(u);
        a += 1;
    }

    ds.sort_unstable();
    ds.into_iter()
        .filter(|&d| d >= 2)
        .map(|d| {
            let mut aa = vec![d, uv, uw, vw];
            aa.sort_unstable();
            Candidate {
                a: aa,
                family: "bad_triple_plus_one".to_string(),
                primes: vec![u, v, w],
            }
        })
        .collect()
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Offsets adversariales (STARTS de intervalo, listos para `Instance::new`)
/// para A fijo: para cada ancla c = t·d (d = producto de ≥ 2 primos
/// estructurales de A, t ≤ t_max coprimo con el radical), TODAS las
/// ventanas que contienen c (barrido denso local — explora los dodges
/// de potencias exhaustivamente). Prioridad: producto completo primero,
/// después pares por valor descendente, después el resto.
///
/// Determinista, sin duplicados, a lo sumo `cap` starts.
pub fn adversarial_starts(a: &[u64], t_max: u64, cap: usize) -> Vec<u128> {
    let inst = Instance::new(a.to_vec(), 1);
    let mut primes: Vec<u64> = inst.target().keys().copied().collect();
    // solo los (≤ 4) primos estructurales más grandes: alinear múltiplos
    // de primos chicos (2, 3, ...) no le sirve al adversario
    primes.sort_unstable();
    if primes.len() > 4 {
        primes = primes[primes.len() - 4..].to_vec();
    }
    let m = u128::from(inst.interval_len());
    let rad: u128 = primes.iter().map(|&p| u128::from(p)).product();

    // divisores ancla: subconjuntos de tamaño ≥ 2
    let mut divisors: Vec<(usize, u128)> = Vec::new();
    for size in 2..=primes.len() {
        for c in combos(&primes, size) {
            divisors.push((size, c.iter().map(|&p| u128::from(p)).product()));
        }
    }
    // prioridad: producto completo primero, luego tamaño 2 por valor desc,
    // luego tamaños intermedios por (tamaño desc, valor desc)
    divisors.sort_by(|x, y| {
        let full = primes.len();
        let key = |&(s, v): &(usize, u128)| {
            if s == full {
                (0usize, 0i128, 0i128)
            } else if s == 2 {
                (1, -(v as i128), 0)
            } else {
                (2, -(s as i128), -(v as i128))
            }
        };
        key(x).cmp(&key(y))
    });

    let mut seen: HashSet<u128> = HashSet::new();
    let mut out: Vec<u128> = Vec::new();
    'outer: for &(_, d) in &divisors {
        for t in 1..=t_max {
            if gcd_u128(u128::from(t), rad) != 1 {
                continue;
            }
            let c = u128::from(t) * d;
            let lo = if c > m { c - m + 1 } else { 1 };
            for s in lo..=c {
                if seen.insert(s) {
                    out.push(s);
                    if out.len() >= cap {
                        break 'outer;
                    }
                }
            }
        }
    }
    out
}

/// Evalúa f(A, x) contra una cota: `Exact` con el mínimo real si f ≤ bound,
/// `ExceedsBound` si no hay cubrimiento de tamaño ≤ bound.
pub fn assess(a: &[u64], start: u128, bound: usize) -> Verdict {
    let inst = Instance::new(a.to_vec(), start);
    match min_cover_bounded(&inst, bound) {
        Some(cover) => {
            debug_assert!(inst.covers(&cover.elements));
            Verdict::Exact {
                f: cover.elements.len(),
                witness: cover.elements,
            }
        }
        None => Verdict::ExceedsBound,
    }
}
