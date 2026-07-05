//! Tests de `extend12` — descenso n=12 ∧ k=6 (diseño §2.7; contrato §5, §8).
//!
//! El cliente real (E₁₁(5)) llega en el paso 4; acá se prueba con análogos
//! SINTÉTICOS chicos (s=3, n=5) cuya respuesta se computa de forma
//! INDEPENDIENTE por fuerza bruta sobre la grilla entera del plano
//! (distgeom/reticulo), verificando que:
//!   (a) el backtracking encuentra la extensión conocida (soundness del
//!       certificado),
//!   (b) las podas nunca descartan una extensión válida (toda extensión
//!       entera de la fuerza bruta aparece como survivor),
//!   (c) ningún survivor es inválido (cada uno pasa el char-poly PSD∧rango≤2
//!       exacto y tiene z estrictamente mayor que todas las viejas).

use fewdist::algnum::{AlgNum, NumberField};
use fewdist::colorgraph::{eidx, num_edges, Coloring};
use fewdist::extend12::{
    descend, descent_to_json, n10_bases, q_add, q_lift, q_mul, q_sign, q_sub, BaseClass,
    DescentOpts, QuadAn,
};
use num_bigint::BigInt;
use num_rational::BigRational;

// ───────────────────────── utilidades de test ──────────────────────────

fn rat(n: i64) -> BigRational {
    BigRational::from(BigInt::from(n))
}

fn qnum(field: &NumberField, n: i64) -> AlgNum {
    field.from_rational(rat(n))
}

type Pt = (i64, i64);

fn sqd(a: Pt, b: Pt) -> i64 {
    (a.0 - b.0) * (a.0 - b.0) + (a.1 - b.1) * (a.1 - b.1)
}

/// Construye una `BaseClass` sobre `Q` (cuerpo racional) a partir de las
/// coordenadas enteras de `K` y de la asignación `dist² → índice de color`.
/// `y[c]` = distancia² del color `c` (por convención `y[0] = 1`).
fn base_from_points(pts: &[Pt], color_of_sqd: &dyn Fn(i64) -> u8, ycolors: &[i64]) -> BaseClass {
    let n = pts.len();
    let field = NumberField::rationals();
    let mut vec = vec![0u8; num_edges(n)];
    for i in 1..n {
        for j in 0..i {
            vec[eidx(i, j)] = color_of_sqd(sqd(pts[i], pts[j]));
        }
    }
    let coloring = Coloring::from_vec(n, vec);
    let s_used = ycolors.len();
    let y: Vec<AlgNum> = ycolors.iter().map(|&d| qnum(&field, d)).collect();
    let mut counts = vec![0usize; s_used];
    for &c in coloring.vec() {
        counts[c as usize] += 1;
    }
    let mut class_order: Vec<u8> = (0..s_used as u8).collect();
    class_order.sort_by(|&a, &b| ycolors[b as usize].cmp(&ycolors[a as usize]));
    let profile = class_order.iter().map(|&c| counts[c as usize]).collect();
    BaseClass {
        index: 0,
        sol: 0,
        coloring,
        field,
        y,
        class_order,
        profile,
    }
}

// ── config positiva: {(0,0),(0,1),(0,2),(2,0),(2,1)}, dists² {1,4,5,8},
//    perfil (1,3,3,3), diámetro 8 único; borrando (2,0) queda K de 4 puntos
//    con dists {1,4,5} cada una mult 2.
fn positive_k() -> (Vec<Pt>, BaseClass) {
    let kpts: Vec<Pt> = vec![(0, 0), (0, 1), (0, 2), (2, 1)];
    // color 0 = dist²1, color 1 = dist²4, color 2 = dist²5.
    let color_of = |d: i64| -> u8 {
        match d {
            1 => 0,
            4 => 1,
            5 => 2,
            _ => panic!("dist² inesperada en K: {d}"),
        }
    };
    let base = base_from_points(&kpts, &color_of, &[1, 4, 5]);
    (kpts, base)
}

/// Fuerza bruta INDEPENDIENTE: puntos enteros `p` que extienden `K` a un
/// perfil `(1, t, t, t)` con las mismas 3 distancias viejas alcanzando
/// mult `t` y un nuevo diámetro único (mult 1) estrictamente mayor.
/// Devuelve `(p, u_idx, z, [dist²(p,K[w]) para w≠u en orden creciente])`.
fn brute_extensions(kpts: &[Pt], olddists: &[i64], t: usize) -> Vec<(Pt, usize, i64, Vec<i64>)> {
    use std::collections::BTreeSet;
    let old: BTreeSet<i64> = olddists.iter().copied().collect();
    let kset: BTreeSet<Pt> = kpts.iter().copied().collect();
    let mut out = Vec::new();
    for x in -7..=7 {
        for y in -7..=7 {
            let p = (x, y);
            if kset.contains(&p) {
                continue;
            }
            let five: Vec<Pt> = kpts.iter().copied().chain(std::iter::once(p)).collect();
            // multiset de distancias² del extendido.
            let mut counts: std::collections::BTreeMap<i64, usize> = Default::default();
            for i in 1..five.len() {
                for j in 0..i {
                    *counts.entry(sqd(five[i], five[j])).or_insert(0) += 1;
                }
            }
            let mults: Vec<usize> = {
                let mut v: Vec<usize> = counts.values().copied().collect();
                v.sort_unstable();
                v
            };
            let mut expected = vec![1usize];
            expected.extend(std::iter::repeat_n(t, old.len()));
            expected.sort_unstable();
            if mults != expected {
                continue;
            }
            let singleton = *counts.iter().find(|(_, &m)| m == 1).unwrap().0;
            if singleton != *counts.keys().max().unwrap() {
                continue;
            }
            let mult_t: BTreeSet<i64> = counts
                .iter()
                .filter(|(_, &m)| m == t)
                .map(|(&d, _)| d)
                .collect();
            if mult_t != old {
                continue;
            }
            // partner u = índice del punto de K a distancia z (el diámetro).
            let u = kpts.iter().position(|&kp| sqd(p, kp) == singleton).unwrap();
            let others: Vec<usize> = (0..kpts.len()).filter(|&w| w != u).collect();
            let sig: Vec<i64> = others.iter().map(|&w| sqd(p, kpts[w])).collect();
            out.push((p, u, singleton, sig));
        }
    }
    out
}

// ───────────────────────── tests QuadAn ─────────────────────────────────

#[test]
fn quadan_sign_matches_known_values() {
    let f = NumberField::rationals();
    let w = qnum(&f, 2); // √2
                         // 1 + 1·√2 > 0
    let x = QuadAn {
        a: qnum(&f, 1),
        b: qnum(&f, 1),
        w: w.clone(),
    };
    assert_eq!(q_sign(&f, &x), 1);
    // 1 − 1·√2 < 0  (√2 ≈ 1.414 > 1)
    let y = QuadAn {
        a: qnum(&f, 1),
        b: qnum(&f, -1),
        w: w.clone(),
    };
    assert_eq!(q_sign(&f, &y), -1);
    // 2 − 1·√2 > 0  (√2 < 2)
    let z = QuadAn {
        a: qnum(&f, 2),
        b: qnum(&f, -1),
        w: w.clone(),
    };
    assert_eq!(q_sign(&f, &z), 1);
    // 0 + 0·√2 = 0
    let zero = q_lift(&f, qnum(&f, 0), w.clone());
    assert_eq!(q_sign(&f, &zero), 0);
    // (1+√2)+(1−√2) = 2 > 0 ; (1+√2)−(1+√2) = 0
    assert_eq!(q_sign(&f, &q_add(&f, &x, &y)), 1);
    assert_eq!(q_sign(&f, &q_sub(&f, &x, &x)), 0);
    // (1+√2)(1−√2) = 1 − 2 = −1 < 0
    assert_eq!(q_sign(&f, &q_mul(&f, &x, &y)), -1);
    // (1−√2)² = 3 − 2√2 > 0
    let sq = q_mul(&f, &y, &y);
    assert_eq!(q_sign(&f, &sq), 1);
}

#[test]
fn quadan_exact_zero_via_conjugates() {
    // (a+b√w)(a−b√w) = a² − b²w; con a²=b²w da 0 exacto.
    // a=3, b=1, w=9 ⇒ a²−b²w = 9−9 = 0.
    let f = NumberField::rationals();
    let x = QuadAn {
        a: qnum(&f, 3),
        b: qnum(&f, 1),
        w: qnum(&f, 9),
    };
    let conj = QuadAn {
        a: qnum(&f, 3),
        b: qnum(&f, -1),
        w: qnum(&f, 9),
    };
    assert_eq!(q_sign(&f, &q_mul(&f, &x, &conj)), 0);
}

// ───────────────────────── tests de descenso ───────────────────────────

#[test]
fn skipped_by_count_when_target_too_small() {
    // K con 3 colores mult 2; target = 2 ⇒ a_c = 0 cada uno, Σ = 0 ≠ 3.
    let (_pts, base) = positive_k();
    let opts = DescentOpts {
        target_class_total: 2,
        seed: 1,
    };
    let r = descend(&base, &opts);
    assert!(r.skipped_by_count, "Σa_c ≠ nb−1 debe saltar por conteo");
    assert!(r.survivors.is_empty());
}

#[test]
fn positive_extension_is_found_and_sound() {
    let (kpts, base) = positive_k();
    let opts = DescentOpts {
        target_class_total: 3,
        seed: 1,
    };
    let r = descend(&base, &opts);
    assert!(!r.skipped_by_count);
    assert!(
        !r.survivors.is_empty(),
        "la extensión conocida a (1,3,3,3) debe sobrevivir"
    );

    // (a) La extensión conocida v=(2,0) con u=(0,2)=índice 2 aparece.
    //     others = {0,1,3}; asignación esperada:
    //       (2,0)-(0,0)=4→color1 ; (2,0)-(0,1)=5→color2 ; (2,0)-(2,1)=1→color0
    let expected_partner = 2usize;
    let expected_assignment = vec![1u8, 2, 0];
    let f = &base.field;
    let has_known = r.survivors.iter().any(|s| {
        s.partner == expected_partner
            && s.assignment == expected_assignment
            && q_sign(f, &q_sub(f, &s.z, &q_lift(f, qnum(f, 8), s.z.w.clone()))) == 0
    });
    assert!(has_known, "no se encontró la extensión conocida (u=2, z=8)");

    // (c) Ningún survivor inválido: char-poly de tamaño nb y z estricto.
    for s in &r.survivors {
        assert_eq!(s.charpoly12.len(), kpts.len());
        for &yc in &[1i64, 4, 5] {
            assert!(
                q_sign(f, &q_sub(f, &s.z, &q_lift(f, qnum(f, yc), s.z.w.clone()))) > 0,
                "z debe superar estrictamente cada distancia vieja"
            );
        }
    }

    // (b) Soundness de la poda: TODA extensión entera de la fuerza bruta
    //     independiente aparece como survivor (misma u, asignación, z).
    let brute = brute_extensions(&kpts, &[1, 4, 5], 3);
    assert!(!brute.is_empty(), "la fuerza bruta debe hallar ≥1 extensión");
    for (_p, u, z, sig) in &brute {
        // asignación esperada: color de cada dist² del signature.
        let color_of = |d: i64| -> u8 {
            match d {
                1 => 0,
                4 => 1,
                5 => 2,
                _ => panic!("dist² fuera de las viejas: {d}"),
            }
        };
        let asg: Vec<u8> = sig.iter().map(|&d| color_of(d)).collect();
        let matched = r.survivors.iter().any(|s| {
            s.partner == *u
                && s.assignment == asg
                && q_sign(f, &q_sub(f, &s.z, &q_lift(f, qnum(f, *z), s.z.w.clone()))) == 0
        });
        assert!(
            matched,
            "extensión entera (u={u}, z={z}) NO fue hallada por descend (poda insound)"
        );
    }

    // JSON no vacío y consistente.
    let js = descent_to_json(&r);
    assert!(js.contains("\"format\":\"FEWDE12A\""));
    assert!(js.contains(&format!("\"survivors_count\":{}", r.survivors.len())));
}

#[test]
fn non_extendable_config_has_no_survivors() {
    // Rectángulo 1×3: {(0,0),(0,1),(3,0),(3,1)}, dists² {1,9,10} cada una
    // mult 2; no admite extensión a (1,3,3,3) (verificado por fuerza bruta).
    let kpts: Vec<Pt> = vec![(0, 0), (0, 1), (3, 0), (3, 1)];
    let color_of = |d: i64| -> u8 {
        match d {
            1 => 0,
            9 => 1,
            10 => 2,
            _ => panic!("dist² inesperada: {d}"),
        }
    };
    let base = base_from_points(&kpts, &color_of, &[1, 9, 10]);
    let opts = DescentOpts {
        target_class_total: 3,
        seed: 1,
    };
    let r = descend(&base, &opts);
    assert!(!r.skipped_by_count);
    // La fuerza bruta entera no halla extensiones; descend (exacto sobre R)
    // tampoco debe producir ninguna.
    let brute = brute_extensions(&kpts, &[1, 9, 10], 3);
    assert!(brute.is_empty(), "fuerza bruta: rectángulo no extensible");
    assert!(
        r.survivors.is_empty(),
        "descend no debe inventar extensiones: {:?}",
        r.survivors.iter().map(|s| s.partner).collect::<Vec<_>>()
    );
}

// ────────────────── ruta INCONDICIONAL n=10 (E-F 1996) ──────────────────

/// Regresión de la ruta n=10 sin Wei 2012, a nivel de integración sobre las
/// clases REALES de `E₉(4)` (Erdős–Fishburn 1996 Theorem 1: R9, B, A, T).
/// Perfil de fallo forzado `(1,11,11,11,11)` ⇒ `target_class_total = 11`.
/// Veredicto esperado: R9 corre la búsqueda exacta completa (9 socios) y da
/// 0 survivors; B, A, T mueren por conteo (algún `a_c = 11 − m_c < 0`).
/// TOTAL 0 ⇒ n=10 CERRADO apoyado sólo en E-F 1996.
#[test]
fn n10_descent_over_e9_four_classes_closes_unconditionally() {
    let opts = DescentOpts {
        target_class_total: 11,
        seed: 1,
    };
    let bases = n10_bases();
    assert_eq!(bases.len(), 4, "E₉(4) = 4 clases (E-F 1996)");

    // Conteos por color esperados (sanity de las cuatro clases base).
    let count_by_color = |b: &BaseClass| -> Vec<usize> {
        let mut c = vec![0usize; b.y.len()];
        for &col in b.coloring.vec() {
            c[col as usize] += 1;
        }
        c
    };
    assert_eq!(count_by_color(&bases[0]), vec![9, 9, 9, 9], "R9");
    assert_eq!(count_by_color(&bases[1]), vec![16, 9, 7, 4], "B");
    assert_eq!(count_by_color(&bases[2]), vec![15, 9, 6, 6], "A");
    assert_eq!(count_by_color(&bases[3]), vec![6, 18, 6, 6], "T");

    let mut total = 0usize;
    for (idx, base) in bases.iter().enumerate() {
        let r = descend(base, &opts);
        total += r.survivors.len();
        if idx == 0 {
            // R9: única clase con target factible (a_c = 2 ∀c).
            assert!(!r.skipped_by_count, "R9 no muere por conteo");
            assert_eq!(r.partners_tried, 9, "R9: 9 socios de diámetro");
            assert!(r.z_candidates > 0, "R9 llega a resolver z (no sólo conteo)");
            assert_eq!(
                r.survivors.len(),
                0,
                "R9 debe dar 0 survivors; hallados: {:?}",
                r.survivors
                    .iter()
                    .map(|s| (s.partner, s.assignment.clone()))
                    .collect::<Vec<_>>()
            );
        } else {
            // B, A, T: muertas por conteo.
            assert!(r.skipped_by_count, "clase idx={idx} debe morir por conteo");
            assert!(r.survivors.is_empty());
        }
    }
    assert_eq!(total, 0, "TOTAL survivors E₉(4) = 0 ⇒ n=10 cerrado sin Wei 2012");
}
