//! Tests de `algnum::sign` — signo EXACTO, `is_zero`, orden total (`cmp`)
//! y envoltura diádica (`enclose`) de elementos de `Q(α)` (contrato paso 3
//! §2.4). Cero flotantes: los veredictos salen de Sturm sobre `IntPoly` y
//! de evaluación por intervalos diádicos con refinamiento del intervalo
//! aislante de α.
//!
//! Casos: signos conocidos en `Q(2cos(π/7))` (cúbico irreducible);
//! `√2+√3−√5 > 0` vía el minpoly (grado 8) del elemento; e igualdad exacta
//! detectada SIN colgar en un cuerpo con minpoly REDUCIBLE
//! (`(t²−2)(t²−3)`), donde un representante no literalmente nulo se anula
//! en α y debe dar `0` por el chequeo de cuerpo (gcd con el minpoly).

use fewdist::algnum::{IntPoly, NumberField};
use num_bigint::BigInt;
use num_rational::BigRational;
use std::cmp::Ordering;

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// Valor exacto de un diádico como racional (oráculo de los tests).
fn dy_to_rat(d: &fewdist::dyadic::Dyadic) -> BigRational {
    let two = BigRational::from(BigInt::from(2));
    let mut r = BigRational::from(d.mantissa().clone());
    let e = d.exp();
    for _ in 0..e.unsigned_abs() {
        if e >= 0 {
            r *= &two;
        } else {
            r /= &two;
        }
    }
    r
}

/// Cuerpo `Q[t]/(p)` anclado en la ÚNICA raíz real de `p` en `(lo, hi)`
/// (sin flotantes: `sturm_isolate` + `cmp_rational` exacto). `p` NO tiene
/// por qué ser irreducible; sí squarefree.
fn field_with_root_in(p: IntPoly, lo: BigRational, hi: BigRational) -> NumberField {
    let root = fewdist::algnum::sturm_isolate(&p)
        .into_iter()
        .find(|r| r.cmp_rational(&lo) == Ordering::Greater && r.cmp_rational(&hi) == Ordering::Less)
        .expect("raíz esperada en el rango dado");
    NumberField::new(p, root.interval.clone()).expect("p squarefree por construcción")
}

// ---------- signos conocidos en Q(2cos(π/7)) ----------

#[test]
fn signos_conocidos_en_q_2cos_pi_7() {
    // p = t³ + t² − 2t − 1, α = 2cos(π/7) ≈ 1.24698, raíz real en (1, 2).
    let field = field_with_root_in(IntPoly::from_i64(&[-1, -2, 1, 1]), rat(1, 1), rat(2, 1));
    let alpha = field.gen();
    let one = field.from_rational(BigRational::from(BigInt::from(1)));
    let two = field.from_rational(BigRational::from(BigInt::from(2)));

    // α > 0, α − 1 > 0, α − 2 < 0, 2 − α > 0.
    assert_eq!(field.sign(&alpha), 1, "α ≈ 1.247 > 0");
    assert_eq!(field.sign(&field.sub(&alpha, &one)), 1, "α − 1 > 0");
    assert_eq!(field.sign(&field.sub(&alpha, &two)), -1, "α − 2 < 0");
    assert_eq!(field.sign(&field.sub(&two, &alpha)), 1, "2 − α > 0");

    // α² ≈ 1.555 ⇒ α² − 2 < 0, α² − 1 > 0.
    let a2 = field.mul(&alpha, &alpha);
    assert_eq!(field.sign(&field.sub(&a2, &two)), -1, "α² − 2 < 0");
    assert_eq!(field.sign(&field.sub(&a2, &one)), 1, "α² − 1 > 0");

    // orden total contra racionales embebidos.
    assert_eq!(field.cmp(&alpha, &two), Ordering::Less);
    assert_eq!(field.cmp(&alpha, &one), Ordering::Greater);
    assert_eq!(field.cmp(&two, &alpha), Ordering::Greater);
    assert_eq!(field.cmp(&alpha, &alpha), Ordering::Equal);

    // is_zero sólo para el cero real.
    assert!(!field.is_zero(&alpha));
    assert!(field.is_zero(&field.sub(&alpha, &alpha)));
    assert!(field.is_zero(&field.from_rational(BigRational::from(BigInt::from(0)))));
}

// ---------- √2 + √3 − √5 > 0 vía el minpoly (grado 8) del elemento ----------

#[test]
fn sqrt2_mas_sqrt3_menos_sqrt5_positivo() {
    // β = √2 + √3 − √5 ≈ 0.91020. Minpoly (grado 8, squarefree, 8 raíces
    // reales ±√2±√3±√5): t⁸ − 40t⁶ + 352t⁴ − 960t² + 576. La raíz de β es
    // la única en (0, 1).
    let mp = IntPoly::from_i64(&[576, 0, -960, 0, 352, 0, -40, 0, 1]);
    let field = field_with_root_in(mp, rat(0, 1), rat(1, 1));
    assert_eq!(field.degree(), 8);
    let beta = field.gen();

    assert_eq!(field.sign(&beta), 1, "β ≈ 0.910 > 0");
    // 0.9 < β < 1.
    let nine_tenths = field.from_rational(rat(9, 10));
    let one = field.from_rational(BigRational::from(BigInt::from(1)));
    assert_eq!(field.cmp(&beta, &nine_tenths), Ordering::Greater, "β > 9/10");
    assert_eq!(field.cmp(&beta, &one), Ordering::Less, "β < 1");
    assert_eq!(field.sign(&field.sub(&beta, &one)), -1, "β − 1 < 0");
}

// ---------- igualdad exacta SIN colgar (minpoly reducible) ----------

#[test]
fn igualdad_exacta_sin_colgar_cuerpo_reducible() {
    // p = t⁴ − 5t² + 6 = (t² − 2)(t² − 3), squarefree pero REDUCIBLE.
    // Anclado en α = √2 ∈ (1.3, 1.5). El representante t² − 2 NO es
    // literalmente cero pero vale 0 en α: `sign` debe devolver 0 por el
    // chequeo de cuerpo (gcd con el minpoly), sin refinar hasta el
    // infinito.
    let field = field_with_root_in(IntPoly::from_i64(&[6, 0, -5, 0, 1]), rat(13, 10), rat(3, 2));
    let alpha = field.gen();
    let a2 = field.mul(&alpha, &alpha); // representa t² (valor exacto 2)
    let two = field.from_rational(BigRational::from(BigInt::from(2)));
    let three = field.from_rational(BigRational::from(BigInt::from(3)));

    // α² − 2 = 0 exacto (rep = t² − 2, no literal cero).
    let diff = field.sub(&a2, &two);
    assert!(diff.coeffs.iter().any(|c| c != &BigRational::from(BigInt::from(0))),
            "el representante NO es literalmente cero");
    assert_eq!(field.sign(&diff), 0, "α² − 2 = 0 exacto");
    assert!(field.is_zero(&diff));
    assert_eq!(field.cmp(&a2, &two), Ordering::Equal, "α² = 2");

    // α² − 3 = −1 < 0 (α² = 2).
    assert_eq!(field.sign(&field.sub(&a2, &three)), -1, "α² − 3 < 0");

    // igualdad trivial (rep literal cero) y orden reflexivo.
    assert!(field.is_zero(&field.sub(&alpha, &alpha)));
    assert_eq!(field.cmp(&alpha, &alpha), Ordering::Equal);
}

// ---------- enclose: envoltura diádica sound ----------

#[test]
fn enclose_es_sound_y_estrecha() {
    // α = 2cos(π/7) ≈ 1.24698 en Q(t³ + t² − 2t − 1).
    let field = field_with_root_in(IntPoly::from_i64(&[-1, -2, 1, 1]), rat(1, 1), rat(2, 1));
    let alpha = field.gen();
    let iv = field.enclose(&alpha, 30);
    let lo_r = dy_to_rat(iv.lo());
    let hi_r = dy_to_rat(iv.hi());

    // sound: lo ≤ α ≤ hi (chequeo exacto vía sign de la diferencia).
    assert!(field.sign(&field.sub(&alpha, &field.from_rational(lo_r.clone()))) >= 0,
            "α ≥ lo");
    assert!(field.sign(&field.sub(&alpha, &field.from_rational(hi_r.clone()))) <= 0,
            "α ≤ hi");
    // estrecha: ancho < 1/1000.
    assert!(&hi_r - &lo_r < rat(1, 1000), "envoltura suficientemente fina");
}
