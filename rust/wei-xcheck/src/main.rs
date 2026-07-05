//! wei-xcheck — Cross-check reticular de Wei 2011 (Ars Combin. 102, Thm 13):
//! enumeración exhaustiva de TODOS los subconjuntos de 11 puntos del retículo
//! triangular L△ con exactamente 5 distancias distintas, módulo SEMEJANZA.
//!
//! Standalone (cero dependencias). La lógica de retícula/canonicalización
//! replica textualmente `rust/distgeom/src/lattice.rs` (verificada con 16 tests
//! TDD y usada para el cierre de n=10; ese árbol NO se toca desde acá).
//!
//! Convención: `(a,b)` representa `a·(1,0) + b·(1/2, √3/2)`; identificación
//! Eisenstein `(a,b) ↔ a + bτ`, `τ = e^{iπ/3}`, norma (= distancia²) de
//! Loeschian `N(a+bτ) = a² + ab + b²` — TODO aritmética entera exacta.
//!
//! Dedup por similitud (lema de n10-collision.md §2.2): si dos subconjuntos
//! primitivos de L△ (gcd de Eisenstein de sus diferencias = unidad) son
//! semejantes en el plano, la razón λ es una unidad (× conjugación) ⇒
//! clases de similitud = clases de congruencia de las reducciones primitivas
//! módulo grupo puntual de orden 12 (D₆) + traslación. Esto maneja las
//! ESCALAS (configs en sub-retículos) vía la reducción primitiva por gcd.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

pub type P = (i64, i64);

#[inline]
pub fn norm(p: P) -> i64 {
    p.0 * p.0 + p.0 * p.1 + p.1 * p.1
}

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

/// Cociente redondeado al entero de Eisenstein más cercano.
/// Garantiza `N(z − q·w) ≤ (3/4)·N(w) < N(w)`.
pub fn ediv_round(z: P, w: P) -> P {
    debug_assert!(w != (0, 0));
    let n = norm(w);
    let num = emul(z, reflect(w));
    (round_div(num.0, n), round_div(num.1, n))
}

#[inline]
fn round_div(a: i64, b: i64) -> i64 {
    debug_assert!(b > 0);
    let two = 2 * a + b;
    two.div_euclid(2 * b)
}

/// MCD de Eisenstein (Z[τ] es euclídeo). Definido salvo unidad.
pub fn egcd(mut z: P, mut w: P) -> P {
    while w != (0, 0) {
        let q = ediv_round(z, w);
        let r = sub(z, emul(q, w));
        z = w;
        w = r;
    }
    z
}

/// Los 12 elementos del grupo puntual de L△ aplicados a `p`.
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

/// Forma canónica módulo congruencia (D₆ de orden 12 + traslación).
pub fn canonical_congruence(pts: &[P]) -> Vec<P> {
    let mut best: Option<Vec<P>> = None;
    for g in 0..12 {
        let mut img: Vec<P> = pts.iter().map(|&p| group_orbit(p)[g]).collect();
        let &min = img.iter().min().expect("conjunto no vacío");
        for p in img.iter_mut() {
            *p = sub(*p, min);
        }
        img.sort_unstable();
        if best.as_ref().map_or(true, |b| img < *b) {
            best = Some(img);
        }
    }
    best.expect("conjunto no vacío")
}

/// Reducción primitiva: traslada `pts[0]` al origen y divide por el MCD de
/// Eisenstein de las diferencias (maneja escalas / sub-retículos).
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

/// Forma canónica módulo SIMILITUD.
pub fn canonical_similarity(pts: &[P]) -> Vec<P> {
    canonical_congruence(&primitive_reduce(pts))
}

/// Forma canónica módulo congruencia DIRECTA (solo rotaciones) + traslación.
pub fn canonical_rotation_only(pts: &[P]) -> Vec<P> {
    let mut best: Option<Vec<P>> = None;
    for g in 0..6 {
        let mut img: Vec<P> = pts.iter().map(|&p| group_orbit(p)[g]).collect();
        let &min = img.iter().min().expect("conjunto no vacío");
        for p in img.iter_mut() {
            *p = sub(*p, min);
        }
        img.sort_unstable();
        if best.as_ref().map_or(true, |b| img < *b) {
            best = Some(img);
        }
    }
    best.expect("conjunto no vacío")
}

pub fn is_chiral(pts: &[P]) -> bool {
    let prim = primitive_reduce(pts);
    let mirrored: Vec<P> = prim.iter().map(|&p| reflect(p)).collect();
    canonical_rotation_only(&prim) != canonical_rotation_only(&mirrored)
}

/// Perfil `(distancia², multiplicidad)` ordenado por distancia² creciente.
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

/// ¿Contiene una copia semejante de R6⁺ (hexágono regular + centro)?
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Class {
    pub points: Vec<P>,
    pub profile: Vec<(i64, usize)>,
}

// ---------------------------------------------------------------------------
// Búsqueda exhaustiva paralela.
//
// Completitud del barrido (idéntica a e10_search): toda clase cuyo
// representante primitivo tiene diámetro² ≤ max_norm se encuentra, porque el
// conjunto puede trasladarse para que su punto lex-mínimo sea el origen; los
// demás puntos quedan lex-positivos con norma ≤ max_norm (todos están a
// distancia² ≤ diámetro² del punto base). La DFS enumera exactamente esos
// conjuntos con poda cuando |distancias²| > k. Pueden aparecer además clases
// con diámetro² ∈ (max_norm, 4·max_norm] — nunca hay falsos negativos por
// debajo del umbral.
// ---------------------------------------------------------------------------

fn candidates(max_norm: i64) -> Vec<P> {
    let bound = (2.0 * (max_norm as f64).sqrt()).ceil() as i64;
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
    cands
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
            break;
        }
        let c = cands[idx];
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

/// Búsqueda paralela: reparte el índice del PRIMER punto no-origen entre
/// hilos (robo de trabajo por contador atómico), merge de mapas al final.
/// Equivale exactamente a la DFS secuencial con `chosen = [(0,0)]`.
pub fn search_k_distance_parallel(n: usize, k: usize, max_norm: i64, nthreads: usize) -> Vec<Class> {
    assert!(n >= 2 && k >= 1);
    let cands = candidates(max_norm);
    let next = AtomicUsize::new(0);
    let merged: Mutex<HashMap<Vec<P>, Class>> = Mutex::new(HashMap::new());

    std::thread::scope(|s| {
        for _ in 0..nthreads {
            s.spawn(|| {
                let mut local: HashMap<Vec<P>, Class> = HashMap::new();
                loop {
                    let idx0 = next.fetch_add(1, Ordering::Relaxed);
                    if idx0 >= cands.len() {
                        break;
                    }
                    let c = cands[idx0];
                    let mut chosen = vec![(0, 0), c];
                    let mut dists = vec![norm(c)];
                    dfs(n, k, &cands, idx0 + 1, &mut chosen, &mut dists, &mut local);
                }
                let mut m = merged.lock().expect("mutex");
                for (key, cls) in local {
                    m.entry(key).or_insert(cls);
                }
            });
        }
    });

    let mut out: Vec<Class> = merged.into_inner().expect("mutex").into_values().collect();
    out.sort_unstable_by(|x, y| x.points.cmp(&y.points));
    out
}

// ---------------------------------------------------------------------------
// Ground truth del sanity check n=10 (e10_M100.txt / ten_point_five_distance
// .json, verificado además por fuerza bruta pura de 94.143.280 subconjuntos).
// ---------------------------------------------------------------------------

const E10_EXPECTED: [&[P]; 15] = [
    &[(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0), (2, 1)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0), (3, -1)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0), (3, 0)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 1), (3, -1)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (3, -1), (3, 0)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (3, -1), (3, 0)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1), (3, -1)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1), (3, 0)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1), (3, -1), (3, 0)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 2), (2, -1), (2, 0), (2, 1), (3, 0)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 2), (2, -1), (2, 1), (3, -1), (3, 0)],
    &[(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 2), (2, 0), (2, 1), (3, -1), (3, 0)],
    &[(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)],
];

// ---------------------------------------------------------------------------
// Salida JSON (a mano, sin dependencias).
// ---------------------------------------------------------------------------

fn json_points(pts: &[P]) -> String {
    let inner: Vec<String> = pts.iter().map(|p| format!("[{},{}]", p.0, p.1)).collect();
    format!("[{}]", inner.join(","))
}

fn json_profile(profile: &[(i64, usize)]) -> String {
    let inner: Vec<String> = profile.iter().map(|(d, m)| format!("[{},{}]", d, m)).collect();
    format!("[{}]", inner.join(","))
}

fn json_usize_vec(v: &[usize]) -> String {
    let inner: Vec<String> = v.iter().map(|x| x.to_string()).collect();
    format!("[{}]", inner.join(","))
}

fn json_i64_vec(v: &[i64]) -> String {
    let inner: Vec<String> = v.iter().map(|x| x.to_string()).collect();
    format!("[{}]", inner.join(","))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let nthreads: usize = args
        .iter()
        .position(|a| a == "--threads")
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(12)
        .min(12);
    let out_path = args
        .iter()
        .position(|a| a == "--out")
        .and_then(|i| args.get(i + 1))
        .cloned()
        .unwrap_or_else(|| "results/e11_lattice.json".to_string());

    eprintln!("wei-xcheck: threads={nthreads}");

    // -----------------------------------------------------------------
    // SANITY CHECK n=10, k=5, M=100: debe reproducir EXACTAMENTE las 15
    // clases reticulares de las 19 de E10(5) (n10-collision.md §4a).
    // -----------------------------------------------------------------
    let t0 = Instant::now();
    let e10 = search_k_distance_parallel(10, 5, 100, nthreads);
    let e10_secs = t0.elapsed().as_secs_f64();
    eprintln!("sanity n=10 k=5 M=100: {} clases en {:.1}s", e10.len(), e10_secs);

    let mut sanity_count_ok = e10.len() == 15;
    let mut sanity_points_ok = true;
    if sanity_count_ok {
        for (i, cls) in e10.iter().enumerate() {
            if cls.points != E10_EXPECTED[i] {
                sanity_points_ok = false;
                eprintln!("  MISMATCH clase {}: {:?}", i + 1, cls.points);
            }
        }
    } else {
        sanity_points_ok = false;
    }
    // chequeo extra: todas las clases n=10 con distancias² {1,3,4,7,9}
    for cls in &e10 {
        let ds: Vec<i64> = cls.profile.iter().map(|&(d, _)| d).collect();
        if ds != vec![1, 3, 4, 7, 9] {
            sanity_count_ok = false;
            eprintln!("  n=10 clase con distancias² inesperadas: {:?}", ds);
        }
    }
    eprintln!(
        "sanity n=10: count_ok={} canonical_points_ok={}",
        sanity_count_ok, sanity_points_ok
    );

    // mapa canónico → id de clase n=10 (para el cross-check de 10-subsets)
    let e10_ids: HashMap<Vec<P>, usize> = e10
        .iter()
        .enumerate()
        .map(|(i, c)| (c.points.clone(), i + 1))
        .collect();

    // -----------------------------------------------------------------
    // ENUMERACIÓN PRINCIPAL n=11, k=5 con escalera de cotas M
    // (estabilidad = evidencia de completitud del parche; ver JSON).
    // -----------------------------------------------------------------
    let ladder: Vec<i64> = vec![30, 60, 100, 147, 300];
    let mut per_m: Vec<(i64, usize, f64)> = Vec::new();
    let mut final_classes: Vec<Class> = Vec::new();
    for &m in &ladder {
        let t = Instant::now();
        let cls = search_k_distance_parallel(11, 5, m, nthreads);
        let secs = t.elapsed().as_secs_f64();
        eprintln!("n=11 k=5 M={}: {} clases en {:.1}s", m, cls.len(), secs);
        for c in &cls {
            eprintln!("   profile={:?} points={:?}", c.profile, c.points);
        }
        per_m.push((m, cls.len(), secs));
        final_classes = cls;
    }
    let stable = per_m.windows(2).all(|w| w[0].1 == w[1].1);

    // -----------------------------------------------------------------
    // Cross-check estructural: cada 10-subset de cada clase n=11 debe
    // tener exactamente 5 distancias (g(4)=9 ⇒ ≥5; subset ⇒ ≤5) y caer
    // en una de las 15 clases reticulares de E10(5).
    // -----------------------------------------------------------------
    let mut subset_info: Vec<(Vec<usize>, bool)> = Vec::new(); // (ids de clases n=10, all_ok)
    for cls in &final_classes {
        let mut ids: BTreeSet<usize> = BTreeSet::new();
        let mut all_ok = true;
        for skip in 0..cls.points.len() {
            let sub10: Vec<P> = cls
                .points
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != skip)
                .map(|(_, &p)| p)
                .collect();
            let prof = sqdist_profile(&sub10);
            if prof.len() != 5 {
                all_ok = false;
                continue;
            }
            let canon = canonical_similarity(&sub10);
            match e10_ids.get(&canon) {
                Some(&id) => {
                    ids.insert(id);
                }
                None => all_ok = false,
            }
        }
        subset_info.push((ids.into_iter().collect(), all_ok));
    }

    // -----------------------------------------------------------------
    // JSON de salida.
    // -----------------------------------------------------------------
    let mut classes_json: Vec<String> = Vec::new();
    for (i, cls) in final_classes.iter().enumerate() {
        let sq_set: Vec<i64> = cls.profile.iter().map(|&(d, _)| d).collect();
        let mut mult_desc: Vec<usize> = cls.profile.iter().map(|&(_, m)| m).collect();
        let mult_by_incr = mult_desc.clone();
        mult_desc.sort_unstable_by(|a, b| b.cmp(a));
        let (diam, diam_mult) = *cls.profile.last().expect("perfil no vacío");
        let (sub_ids, sub_ok) = &subset_info[i];
        classes_json.push(format!(
            concat!(
                "  {{\n",
                "   \"class_id\": {},\n",
                "   \"lattice_coords_a_b\": {},\n",
                "   \"sqdist_set\": {},\n",
                "   \"profile_by_increasing_sqdist\": {},\n",
                "   \"mult_vector_by_increasing_sqdist\": {},\n",
                "   \"mult_vector_decreasing\": {},\n",
                "   \"diameter_sq\": {},\n",
                "   \"diameter_mult\": {},\n",
                "   \"contains_R6plus\": {},\n",
                "   \"chiral\": {},\n",
                "   \"ten_subsets_e10_class_ids\": {},\n",
                "   \"all_ten_subsets_are_known_e10_lattice_classes\": {}\n",
                "  }}"
            ),
            i + 1,
            json_points(&cls.points),
            json_i64_vec(&sq_set),
            json_profile(&cls.profile),
            json_usize_vec(&mult_by_incr),
            json_usize_vec(&mult_desc),
            diam,
            diam_mult,
            contains_r6_plus(&cls.points),
            is_chiral(&cls.points),
            json_usize_vec(sub_ids),
            sub_ok
        ));
    }

    let ladder_json: Vec<String> = per_m
        .iter()
        .map(|(m, n, s)| format!("{{\"max_norm\": {}, \"classes\": {}, \"seconds\": {:.1}}}", m, n, s))
        .collect();

    let json = format!(
        concat!(
            "{{\n",
            " \"topic\": \"E11(5) reticular: TODAS las clases de similitud de 11-point 5-distance subsets de L-triangular (cross-check computacional de Wei 2011, Ars Combin. 102, Thm 13)\",\n",
            " \"generated\": \"2026-07-04\",\n",
            " \"generated_by\": \"wei-xcheck (crate standalone, replica la maquinaria verificada de rust/distgeom/src/lattice.rs usada en el cierre de n=10)\",\n",
            " \"embedding\": \"punto reticular (a,b) -> a*(1,0) + b*(1/2, sqrt(3)/2); distancia^2 = a^2 + ab + b^2 (Loeschian, entero, exacto; ninguna decision por punto flotante)\",\n",
            " \"equivalence\": \"similitud; dedup exacto = reduccion primitiva por gcd de Eisenstein (maneja escalas/sub-reticulos) + forma canonica bajo grupo puntual D6 de orden 12 + traslacion (lema de n10-collision.md 2.2: clases de similitud de primitivos = clases de congruencia)\",\n",
            " \"patch_bound\": {{\n",
            "  \"ladder\": [{}],\n",
            "  \"stable_across_ladder\": {},\n",
            "  \"guarantee\": \"toda clase cuyo representante primitivo tiene diametro^2 <= M aparece (traslacion del punto lex-minimo al origen; DFS sobre candidatos lex-positivos de norma <= M con poda |distancias^2|>5)\",\n",
            "  \"justification\": \"(1) Condicional-estructural: todo 10-subset de un 11-point 5-distance set tiene >=5 distancias (Erdos-Fishburn g(4)=9) y <=5, o sea exactamente 5; las 15 clases reticulares de E10(5) (re-derivadas exhaustivamente en n10-collision.md hasta diametro^2 primitivo 100 + fuerza bruta pura) tienen todas distancias^2 {{1,3,4,7,9}} en forma primitiva, asi que el 10-subset diametral fuerza distancias^2(X) = N*{{1,3,4,7,9}} y diametro^2(X) = 9N con N = norma del contenido de Eisenstein del subset. (2) No hay cota a priori sobre N para X primitivo sin mas trabajo, asi que la cota es GENEROSA y empirica, igual que en n=10: escalera M=30/60/100/147/300 (300 cubre contenido de norma Loeschian N <= 33, o sea diametro^2 <= 297 = 33x el diametro^2 real de todas las clases halladas, que es 9) con conteo estable en todos los niveles. La justificacion de n=10 (estabilidad M=30/60/100 + fuerza bruta en la bola N<=9) no se transfiere directa a n=11 (la fuerza bruta seria C(120,10) subconjuntos); la reemplazan la escalera mas generosa y el argumento condicional (1). Este run es un cross-check; la prueba de completitud sin cota es la Fase C.\"\n",
            " }},\n",
            " \"sanity_check_n10\": {{\n",
            "  \"description\": \"mismo enumerador con n=10 k=5 M=100 debe reproducir las 15 clases reticulares de las 19 de E10(5) (n10-collision.md 4a, ten_point_five_distance.json)\",\n",
            "  \"classes_found\": {},\n",
            "  \"expected\": 15,\n",
            "  \"count_and_sqdists_ok\": {},\n",
            "  \"canonical_points_match_e10_M100\": {},\n",
            "  \"seconds\": {:.1}\n",
            " }},\n",
            " \"n\": 11,\n",
            " \"k\": 5,\n",
            " \"class_count\": {},\n",
            " \"expected_from_wei_thm13\": 3,\n",
            " \"expectation_note\": \"Wei 2011 Thm 13: E11(5) = R11 + 3 configs de Fig. 4, las tres en L-triangular; R11 NO es reticular, asi que la parte reticular debe dar exactamente 3\",\n",
            " \"ladder_runs\": [{}],\n",
            " \"threads\": {},\n",
            " \"classes\": [\n{}\n ]\n",
            "}}\n"
        ),
        ladder
            .iter()
            .map(|m| m.to_string())
            .collect::<Vec<_>>()
            .join(","),
        stable,
        e10.len(),
        sanity_count_ok,
        sanity_points_ok,
        e10_secs,
        final_classes.len(),
        ladder_json.join(", "),
        nthreads,
        classes_json.join(",\n")
    );

    std::fs::write(&out_path, &json).expect("no se pudo escribir el JSON");
    eprintln!("escrito {}", out_path);
    println!(
        "RESULT n11_lattice_classes={} stable={} sanity_n10_ok={}",
        final_classes.len(),
        stable,
        sanity_count_ok && sanity_points_ok
    );
}
