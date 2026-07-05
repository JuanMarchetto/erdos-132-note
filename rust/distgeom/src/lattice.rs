//! Retícula triangular L△ con aritmética entera exacta (normas de Loeschian),
//! formas canónicas módulo similitud, y búsqueda exhaustiva de n-point
//! k-distance sets. Para Erdős #132, Fase B (cierre de n=10 vía Wei 2012).
//!
//! Convención de coordenadas: `(a,b)` representa `a·(1,0) + b·(1/2, √3/2)`.
//! Identificación con enteros de Eisenstein: `(a,b) ↔ a + bτ`, `τ = e^{iπ/3}`,
//! con `τ² = τ − 1` y norma `N(a+bτ) = a² + ab + b²` (número de Loeschian).
//!
//! **Hecho clave (dedup por similitud):** si dos subconjuntos finitos
//! primitivos de L△ (gcd de Eisenstein de sus diferencias = unidad) son
//! semejantes como conjuntos del plano, la razón de semejanza λ es un
//! cociente de enteros de Eisenstein u/v en términos mínimos; v divide todas
//! las diferencias del primero y u todas las del segundo, luego u, v son
//! unidades y λ es una unidad (× conjugación si invierte orientación).
//! Por lo tanto: clases de similitud = clases de congruencia de las
//! reducciones primitivas módulo el grupo puntual de orden 12 + traslación.

use std::collections::{HashMap, HashSet};

/// Punto de la retícula en base `{1, τ}`.
pub type P = (i64, i64);

/// Norma de Loeschian: distancia² desde el origen (exacta, entera).
#[inline]
pub fn norm(p: P) -> i64 {
    p.0 * p.0 + p.0 * p.1 + p.1 * p.1
}

/// Resta de puntos/vectores.
#[inline]
pub fn sub(p: P, q: P) -> P {
    (p.0 - q.0, p.1 - q.1)
}

/// Rotación por 60° = multiplicación por τ: `(a,b) ↦ (−b, a+b)`.
#[inline]
pub fn rot60(p: P) -> P {
    (-p.1, p.0 + p.1)
}

/// Reflexión (conjugación de Eisenstein): `a+bτ ↦ (a+b) − bτ`.
#[inline]
pub fn reflect(p: P) -> P {
    (p.0 + p.1, -p.1)
}

/// Multiplicación de Eisenstein: `(a+bτ)(c+dτ) = (ac − bd) + (ad+bc+bd)τ`.
#[inline]
pub fn emul(z: P, w: P) -> P {
    (z.0 * w.0 - z.1 * w.1, z.0 * w.1 + z.1 * w.0 + z.1 * w.1)
}

/// Cociente redondeado al entero de Eisenstein más cercano (coordenada a
/// coordenada en base `{1,τ}`). Garantiza `N(z − q·w) ≤ (3/4)·N(w) < N(w)`.
pub fn ediv_round(z: P, w: P) -> P {
    debug_assert!(w != (0, 0));
    let n = norm(w);
    // z / w = z·conj(w) / N(w); conj = reflect.
    let num = emul(z, reflect(w));
    (round_div(num.0, n), round_div(num.1, n))
}

/// División entera redondeada al más cercano (mitades hacia arriba).
#[inline]
fn round_div(a: i64, b: i64) -> i64 {
    debug_assert!(b > 0);
    let two = 2 * a + b; // 2a/2b + 1/2
    two.div_euclid(2 * b)
}

/// MCD de Eisenstein por algoritmo de Euclides (Z[τ] es euclídeo).
/// Resultado definido salvo unidad; `egcd(z, 0) = z`.
pub fn egcd(mut z: P, mut w: P) -> P {
    while w != (0, 0) {
        let q = ediv_round(z, w);
        let r = sub(z, emul(q, w));
        z = w;
        w = r;
    }
    z
}

/// Los 12 elementos del grupo puntual de L△ aplicados a `p`:
/// rotaciones τ^k (k=0..5) y sus composiciones con la reflexión.
fn group_orbit(p: P) -> [P; 12] {
    let mut out = [(0, 0); 12];
    let mut q = p;
    for k in 0..6 {
        out[k] = q;
        out[k + 6] = reflect(q);
        q = rot60(q);
    }
    out
}

/// Forma canónica módulo congruencia (grupo puntual de orden 12 + traslación):
/// para cada simetría, traslada el mínimo lexicográfico al origen, ordena,
/// y devuelve la imagen lexicográficamente mínima.
pub fn canonical_congruence(pts: &[P]) -> Vec<P> {
    let mut best: Option<Vec<P>> = None;
    for g in 0..12 {
        let mut img: Vec<P> = pts.iter().map(|&p| group_orbit(p)[g]).collect();
        let &min = img.iter().min().expect("conjunto no vacío");
        for p in img.iter_mut() {
            *p = sub(*p, min);
        }
        img.sort_unstable();
        if best.as_ref().is_none_or(|b| img < *b) {
            best = Some(img);
        }
    }
    best.expect("conjunto no vacío")
}

/// Reducción primitiva: traslada `pts[0]` al origen y divide todas las
/// diferencias por su MCD de Eisenstein. El resultado es un conjunto de L△
/// semejante al original cuyas diferencias tienen gcd unidad.
pub fn primitive_reduce(pts: &[P]) -> Vec<P> {
    assert!(!pts.is_empty());
    let base = pts[0];
    let diffs: Vec<P> = pts.iter().map(|&p| sub(p, base)).collect();
    let mut g = (0, 0);
    for &d in &diffs {
        g = egcd(g, d);
    }
    if norm(g) <= 1 {
        return diffs;
    }
    diffs
        .iter()
        .map(|&d| {
            let q = ediv_round(d, g);
            debug_assert_eq!(emul(q, g), d, "la división por el gcd debe ser exacta");
            q
        })
        .collect()
}

/// Forma canónica módulo SIMILITUD (ver nota del módulo): congruencia
/// canónica de la reducción primitiva.
pub fn canonical_similarity(pts: &[P]) -> Vec<P> {
    canonical_congruence(&primitive_reduce(pts))
}

/// Forma canónica módulo congruencia DIRECTA (solo rotaciones, sin
/// reflexiones) + traslación.
pub fn canonical_rotation_only(pts: &[P]) -> Vec<P> {
    let mut best: Option<Vec<P>> = None;
    for g in 0..6 {
        let mut img: Vec<P> = pts.iter().map(|&p| group_orbit(p)[g]).collect();
        let &min = img.iter().min().expect("conjunto no vacío");
        for p in img.iter_mut() {
            *p = sub(*p, min);
        }
        img.sort_unstable();
        if best.as_ref().is_none_or(|b| img < *b) {
            best = Some(img);
        }
    }
    best.expect("conjunto no vacío")
}

/// ¿Es la configuración quiral (no congruente-directa con su imagen espejo)?
/// Una config quiral cuenta DOS veces si la equivalencia es la similitud
/// directa (sin reflexiones) y una sola si se admiten reflexiones.
pub fn is_chiral(pts: &[P]) -> bool {
    let prim = primitive_reduce(pts);
    let mirrored: Vec<P> = prim.iter().map(|&p| reflect(p)).collect();
    canonical_rotation_only(&prim) != canonical_rotation_only(&mirrored)
}

/// Multiset de distancias²: pares `(distancia², multiplicidad)` ordenados
/// por distancia² creciente. Suma de multiplicidades = C(n,2).
pub fn sqdist_profile(pts: &[P]) -> Vec<(i64, usize)> {
    let mut counts: HashMap<i64, usize> = HashMap::new();
    for i in 0..pts.len() {
        for j in (i + 1)..pts.len() {
            *counts.entry(norm(sub(pts[i], pts[j]))).or_insert(0) += 1;
        }
    }
    let mut v: Vec<(i64, usize)> = counts.into_iter().collect();
    v.sort_unstable();
    v
}

/// ¿Contiene el conjunto una copia SEMEJANTE de R6+ (hexágono regular con su
/// centro)? Busca centro `p` y vértice `q` tales que las 6 rotaciones de
/// `q − p` alrededor de `p` estén todas en el conjunto. Esto cubre todas las
/// copias semejantes dentro de L△ (el hexágono queda determinado por centro
/// y un vértice).
pub fn contains_r6_plus(pts: &[P]) -> bool {
    let set: HashSet<P> = pts.iter().copied().collect();
    for &p in pts {
        for &q in pts {
            if p == q {
                continue;
            }
            let mut v = sub(q, p);
            let mut all = true;
            for _ in 0..6 {
                if !set.contains(&(p.0 + v.0, p.1 + v.1)) {
                    all = false;
                    break;
                }
                v = rot60(v);
            }
            if all {
                return true;
            }
        }
    }
    false
}

/// Clase de similitud hallada por la búsqueda.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Class {
    /// Representante canónico (reducción primitiva, forma canónica).
    pub points: Vec<P>,
    /// Perfil `(distancia², multiplicidad)` del representante.
    pub profile: Vec<(i64, usize)>,
}

/// Búsqueda exhaustiva: todas las clases de similitud de subconjuntos de L△
/// con exactamente `n` puntos y exactamente `k` distancias distintas, entre
/// las configuraciones cuyo representante primitivo tiene diámetro² ≤ `max_norm`.
///
/// Completitud: todo conjunto con diámetro² ≤ `max_norm` puede trasladarse
/// para que su punto lexicográficamente mínimo sea el origen; entonces los
/// demás puntos son lex-positivos con norma ≤ `max_norm`. La DFS enumera
/// exactamente esos conjuntos (con poda por número de distancias > k), de
/// modo que ninguna clase con diámetro² ≤ `max_norm` se pierde. (Pueden
/// aparecer además clases con diámetro² ∈ (max_norm, 4·max_norm]; se
/// reportan igual — nunca hay falsos negativos por debajo del umbral.)
pub fn search_k_distance(n: usize, k: usize, max_norm: i64) -> Vec<Class> {
    assert!(n >= 2 && k >= 1);
    // Candidatos: puntos lex-positivos con norma ≤ max_norm.
    let bound = (2.0 * (max_norm as f64).sqrt()).ceil() as i64; // solo para acotar el barrido de índices
    let mut cands: Vec<P> = Vec::new();
    for a in -bound..=bound {
        for b in -bound..=bound {
            let p = (a, b);
            if p > (0, 0) && norm(p) <= max_norm {
                cands.push(p);
            }
        }
    }
    cands.sort_unstable_by_key(|&p| (norm(p), p));

    let mut found: HashMap<Vec<P>, Class> = HashMap::new();
    let mut chosen: Vec<P> = vec![(0, 0)];
    let mut dists: Vec<i64> = Vec::new(); // ordenado, ≤ k elementos
    dfs(n, k, &cands, 0, &mut chosen, &mut dists, &mut found);

    let mut out: Vec<Class> = found.into_values().collect();
    out.sort_unstable_by(|x, y| x.points.cmp(&y.points));
    out
}

fn dfs(
    n: usize,
    k: usize,
    cands: &[P],
    start: usize,
    chosen: &mut Vec<P>,
    dists: &mut Vec<i64>,
    found: &mut HashMap<Vec<P>, Class>,
) {
    if chosen.len() == n {
        if dists.len() == k {
            let canon = canonical_similarity(chosen);
            found.entry(canon.clone()).or_insert_with(|| {
                let profile = sqdist_profile(&canon);
                Class {
                    points: canon,
                    profile,
                }
            });
        }
        return;
    }
    let need = n - chosen.len();
    for idx in start..cands.len() {
        if cands.len() - idx < need {
            break; // no quedan candidatos suficientes
        }
        let c = cands[idx];
        // distancias nuevas que aporta c
        let mut added: Vec<i64> = Vec::with_capacity(chosen.len());
        let mut ok = true;
        let mut new_count = dists.len();
        for &p in chosen.iter() {
            let d = norm(sub(c, p));
            if dists.binary_search(&d).is_err() && added.binary_search(&d).is_err() {
                let pos = added.binary_search(&d).unwrap_err();
                added.insert(pos, d);
                new_count += 1;
                if new_count > k {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        // aplicar
        for &d in &added {
            let pos = dists.binary_search(&d).unwrap_err();
            dists.insert(pos, d);
        }
        chosen.push(c);
        dfs(n, k, cands, idx + 1, chosen, dists, found);
        chosen.pop();
        for &d in &added {
            let pos = dists.binary_search(&d).expect("estaba insertada");
            dists.remove(pos);
        }
    }
}
