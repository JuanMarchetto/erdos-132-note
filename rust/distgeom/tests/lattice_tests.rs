//! Tests TDD para `distgeom::lattice` — búsqueda exhaustiva exacta de
//! n-point k-distance sets en la retícula triangular L△, módulo similitud.
//!
//! Convención: el punto (a,b) representa a·(1,0) + b·(1/2, √3/2).
//! Distancia² entre p y q = norma de Loeschian N(p−q) = x² + xy + y².
//! Identificación Eisenstein: (a,b) ↔ a + bτ con τ = e^{iπ/3}, τ² = τ − 1,
//! N(a+bτ) = a² + ab + b².

use distgeom::lattice::*;

// ---------- aritmética básica ----------

#[test]
fn norm_loeschian_values() {
    assert_eq!(norm((0, 0)), 0);
    assert_eq!(norm((1, 0)), 1);
    assert_eq!(norm((0, 1)), 1);
    assert_eq!(norm((1, -1)), 1);
    assert_eq!(norm((1, 1)), 3);
    assert_eq!(norm((2, -1)), 3);
    assert_eq!(norm((2, 0)), 4);
    assert_eq!(norm((2, 1)), 7);
    assert_eq!(norm((3, -1)), 7);
    assert_eq!(norm((3, 0)), 9);
    assert_eq!(norm((2, 2)), 12);
    assert_eq!(norm((-2, 1)), 3);
}

#[test]
fn rot60_order_six_and_preserves_norm() {
    let p = (5, -3);
    let mut q = p;
    for i in 1..=6 {
        q = rot60(q);
        assert_eq!(norm(q), norm(p));
        if i < 6 {
            assert_ne!(q, p, "rot60^{i} no debe fijar un punto genérico");
        }
    }
    assert_eq!(q, p, "rot60 tiene orden 6");
    // rotación explícita: (1,0) -> (0,1) -> (-1,1) -> (-1,0) -> (0,-1) -> (1,-1)
    assert_eq!(rot60((1, 0)), (0, 1));
    assert_eq!(rot60((0, 1)), (-1, 1));
}

#[test]
fn reflect_is_involution_and_preserves_norm() {
    let p = (4, -7);
    assert_eq!(reflect(reflect(p)), p);
    assert_eq!(norm(reflect(p)), norm(p));
    // conj(a+bτ) = (a+b) − bτ
    assert_eq!(reflect((1, 1)), (2, -1));
}

#[test]
fn eisenstein_mul_matches_tau_squared_rule() {
    // τ·τ = τ − 1 → (0,1)*(0,1) = (-1,1)
    assert_eq!(emul((0, 1), (0, 1)), (-1, 1));
    // (1+τ)(1+τ) = 1 + 2τ + τ² = 3τ → norma 3·... : (1,1)*(1,1) = (0,3)
    assert_eq!(emul((1, 1), (1, 1)), (0, 3));
    // norma multiplicativa
    let z = (3, -2);
    let w = (-1, 4);
    assert_eq!(norm(emul(z, w)), norm(z) * norm(w));
}

#[test]
fn ediv_round_gives_small_remainder() {
    // para todo z, w≠0: r = z − q·w con N(r) < N(w)
    let cases = [
        ((7, 3), (2, 1)),
        ((-5, 9), (1, 1)),
        ((10, -4), (3, 0)),
        ((1, 0), (5, 5)),
    ];
    for (z, w) in cases {
        let q = ediv_round(z, w);
        let r = sub(z, emul(q, w));
        assert!(
            norm(r) < norm(w),
            "N(r)={} !< N(w)={} para z={z:?} w={w:?}",
            norm(r),
            norm(w)
        );
    }
}

#[test]
fn egcd_divides_both_and_is_maximal() {
    // gcd((2,0),(3,0)) es unidad (norma 1)
    let g = egcd((2, 0), (3, 0));
    assert_eq!(norm(g), 1);
    // gcd((2,0),(0,2)) tiene norma 4 (asociado de 2)
    let g = egcd((2, 0), (0, 2));
    assert_eq!(norm(g), 4);
    // gcd(z,0) = z
    assert_eq!(egcd((3, 1), (0, 0)), (3, 1));
}

// ---------- formas canónicas ----------

#[test]
fn canonical_congruence_invariant_under_group_and_translation() {
    let pts = vec![(0, 0), (1, 0), (0, 1), (2, 1)];
    let base = canonical_congruence(&pts);
    // aplicar rot60 dos veces, reflexión, y trasladar por (7,-3)
    let moved: Vec<P> = pts
        .iter()
        .map(|&p| {
            let q = reflect(rot60(rot60(p)));
            (q.0 + 7, q.1 - 3)
        })
        .collect();
    assert_eq!(canonical_congruence(&moved), base);
}

#[test]
fn canonical_congruence_separates_noncongruent() {
    // camino de 3 puntos vs triángulo
    let tri = vec![(0, 0), (1, 0), (0, 1)];
    let path = vec![(0, 0), (1, 0), (2, 0)];
    assert_ne!(canonical_congruence(&tri), canonical_congruence(&path));
}

#[test]
fn primitive_reduce_undoes_eisenstein_scaling() {
    // rombo unidad
    let rhomb = vec![(0, 0), (1, 0), (0, 1), (1, 1)];
    let base = canonical_similarity(&rhomb);
    // escalar por w=(1,1) (norma 3): rota+escala dentro de L△
    let scaled: Vec<P> = rhomb.iter().map(|&p| emul(p, (1, 1))).collect();
    assert_eq!(canonical_similarity(&scaled), base);
    // escalar por 2
    let doubled: Vec<P> = rhomb.iter().map(|&p| (2 * p.0, 2 * p.1)).collect();
    assert_eq!(canonical_similarity(&doubled), base);
    // y con traslación + simetría
    let messy: Vec<P> = scaled
        .iter()
        .map(|&p| {
            let q = rot60(reflect(p));
            (q.0 - 4, q.1 + 9)
        })
        .collect();
    assert_eq!(canonical_similarity(&messy), base);
}

#[test]
fn sqdist_profile_of_unit_triangle_and_rhombus() {
    let tri = vec![(0, 0), (1, 0), (0, 1)];
    assert_eq!(sqdist_profile(&tri), vec![(1, 3)]);
    let rhomb = vec![(0, 0), (1, 0), (0, 1), (1, 1)];
    assert_eq!(sqdist_profile(&rhomb), vec![(1, 5), (3, 1)]);
}

#[test]
fn chirality_detection() {
    // triángulo equilátero y rombo: aquirales
    assert!(!is_chiral(&[(0, 0), (1, 0), (0, 1)]));
    assert!(!is_chiral(&[(0, 0), (1, 0), (0, 1), (1, 1)]));
    // triángulo escaleno de lados² {1,3,4}: quiral (su espejo no se obtiene
    // por rotación+traslación)
    assert!(is_chiral(&[(0, 0), (2, 0), (0, 1)]));
    // el espejo de un quiral es quiral y tiene la misma clase de similitud
    let t = [(0, 0), (2, 0), (0, 1)];
    let m: Vec<P> = t.iter().map(|&p| reflect(p)).collect();
    assert!(is_chiral(&m));
    assert_eq!(canonical_similarity(&t), canonical_similarity(&m));
}

// ---------- detección de R6+ (hexágono + centro, salvo similitud) ----------

#[test]
fn detects_hexagon_plus_center() {
    let hex_plus: Vec<P> = vec![(0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)];
    assert!(contains_r6_plus(&hex_plus));
    // hexágono escalado por (1,1) alrededor de (5,5), sin puntos extra
    let scaled: Vec<P> = hex_plus
        .iter()
        .map(|&p| {
            let q = emul(p, (1, 1));
            (q.0 + 5, q.1 + 5)
        })
        .collect();
    assert!(contains_r6_plus(&scaled));
    // un triángulo no contiene R6+
    assert!(!contains_r6_plus(&[(0, 0), (1, 0), (0, 1)]));
    // hexágono SIN centro no cuenta
    let hex_only: Vec<P> = vec![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)];
    assert!(!contains_r6_plus(&hex_only));
}

// ---------- búsquedas exhaustivas: regresiones contra clasificaciones conocidas ----------

#[test]
fn search_3_points_1_distance_unique_triangle() {
    let classes = search_k_distance(3, 1, 4);
    assert_eq!(classes.len(), 1);
    assert_eq!(classes[0].profile, vec![(1, 3)]);
}

#[test]
fn search_4_points_2_distances_contains_rhombus() {
    let classes = search_k_distance(4, 2, 9);
    let rhomb = canonical_similarity(&[(0, 0), (1, 0), (0, 1), (1, 1)]);
    assert!(classes.iter().any(|c| c.points == rhomb));
}

/// Regresión dura: Shinohara (Discrete Math. 308 (2008)) — el 12-point
/// 5-distance set es ÚNICO salvo similitud, subconjunto de L△, con
/// distancias² {1,3,4,7,9} y perfil (24,15,12,12,3).
/// (Coordenadas ya re-derivadas independientemente en
/// 132/literature/five_six_distance_sets_plane.json.)
#[test]
fn search_12_points_5_distances_unique_t12() {
    let classes = search_k_distance(12, 5, 9);
    assert_eq!(classes.len(), 1, "T12 debe ser único (Shinohara 2008)");
    assert_eq!(
        classes[0].profile,
        vec![(1, 24), (3, 15), (4, 12), (7, 12), (9, 3)]
    );
}

/// Regresión dura: Szöllősi–Östergård (EJC 27(1) 2020, Thm 16) — de las 3
/// configs máximas de 6 distancias (n=13), exactamente una vive en L△:
/// hexagrama + centro, distancias² {1,3,4,7,9,12}, perfil (24,18,15,12,6,3).
#[test]
fn search_13_points_6_distances_unique_hexagram() {
    let classes = search_k_distance(13, 6, 12);
    assert_eq!(
        classes.len(),
        1,
        "hexagrama+centro debe ser único en L△ (SzÖ 2020 Thm 16)"
    );
    assert_eq!(
        classes[0].profile,
        vec![(1, 24), (3, 18), (4, 15), (7, 12), (9, 6), (12, 3)]
    );
}
