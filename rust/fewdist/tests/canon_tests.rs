//! Canonicidad lex-min bajo Sₙ × S_s (recoloreo por primera aparición).
//! Referencia por fuerza bruta (diseño §2.3); el backtracking con
//! invariantes ("mini-nauty") es del paso 2 y se testeará contra esta.

use fewdist::canon::{canonical_form, is_canonical};
use fewdist::colorgraph::Coloring;

#[test]
fn k3_canonical_representatives() {
    // Los 3 canónicos de n=3 (S–Ö Table 3, s>=3): derivados a mano.
    assert!(is_canonical(&Coloring::from_vec(3, vec![0, 0, 0])));
    assert!(is_canonical(&Coloring::from_vec(3, vec![0, 0, 1])));
    assert!(is_canonical(&Coloring::from_vec(3, vec![0, 1, 2])));
    // Representantes no canónicos de las mismas clases:
    assert!(!is_canonical(&Coloring::from_vec(3, vec![0, 1, 0])));
    assert!(!is_canonical(&Coloring::from_vec(3, vec![0, 1, 1])));
    // No normalizado por primera aparición:
    assert!(!is_canonical(&Coloring::from_vec(3, vec![1, 0, 0])));
}

#[test]
fn canonical_form_maps_class_to_same_representative() {
    let a = Coloring::from_vec(3, vec![0, 1, 0]);
    let b = Coloring::from_vec(3, vec![0, 1, 1]);
    let c = Coloring::from_vec(3, vec![1, 0, 0]);
    let expected = Coloring::from_vec(3, vec![0, 0, 1]);
    assert_eq!(canonical_form(&a), expected);
    assert_eq!(canonical_form(&b), expected);
    assert_eq!(canonical_form(&c), expected);
}

#[test]
fn canonical_form_is_idempotent_and_agrees_with_is_canonical() {
    // Exhaustivo: TODOS los colorings de K4 con s=3 (3^6 = 729).
    let n = 4;
    let m = 6;
    for code in 0..3u32.pow(m as u32) {
        let mut v = vec![0u8; m];
        let mut c = code;
        for x in v.iter_mut() {
            *x = (c % 3) as u8;
            c /= 3;
        }
        let g = Coloring::from_vec(n, v);
        let cf = canonical_form(&g);
        assert!(is_canonical(&cf), "canonical_form no canónico: {:?}", g);
        assert_eq!(canonical_form(&cf), cf, "no idempotente: {:?}", g);
        assert_eq!(
            is_canonical(&g),
            cf == g,
            "is_canonical ≠ punto fijo de canonical_form: {:?}",
            g
        );
    }
}

#[test]
fn canonical_form_invariant_under_vertex_relabeling() {
    // Permutar vértices de un coloring fijo no cambia la forma canónica.
    let g = Coloring::from_vec(5, vec![0, 1, 1, 2, 0, 1, 3, 2, 0, 1]);
    let base = canonical_form(&g);
    // permutación cíclica de vértices (0 1 2 3 4)
    let perm = [1usize, 2, 3, 4, 0];
    let mut v2 = vec![0u8; 10];
    for i in 1..5 {
        for j in 0..i {
            let (a, b) = (perm[i], perm[j]);
            let (hi, lo) = if a > b { (a, b) } else { (b, a) };
            v2[hi * (hi - 1) / 2 + lo] = g.color(i, j);
        }
    }
    let h = Coloring::from_vec(5, v2);
    assert_eq!(canonical_form(&h), base);
}
