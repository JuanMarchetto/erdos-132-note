//! Tests de `algnum::sturm` — secuencia de Sturm exacta, conteo de raíces
//! reales en un intervalo y aislamiento en intervalos diádicos disjuntos
//! (contrato paso 3 §2.2).
//!
//! Convención usada en TODO este archivo: los extremos de cualquier
//! intervalo que se le pase a `sturm_count`/`RealRoot::new` NUNCA
//! coinciden con una raíz de `p` (precondición de la fórmula de Sturm y
//! del invariante del contrato — ver doc de ambas funciones). Por eso los
//! intervalos usan a veces medios enteros (`half_dy`) en vez de enteros.

use fewdist::algnum::{sturm_count, sturm_isolate, IntPoly, RealRoot};
use fewdist::dyadic::{Dyadic, DyInterval};
use num_bigint::BigInt;
use num_rational::BigRational;

fn ip(c: &[i64]) -> IntPoly {
    IntPoly::from_i64(c)
}

fn dy(k: i64) -> Dyadic {
    Dyadic::from_int(k)
}

/// `k/2` como diádico exacto (para extremos que evitan raíces enteras).
fn half_dy(k: i64) -> Dyadic {
    Dyadic::from_ratio_pow2(k, 1)
}

fn iv(lo: i64, hi: i64) -> DyInterval {
    DyInterval::new(dy(lo), dy(hi))
}

// ---------- sturm_count ----------

#[test]
fn conteo_sin_raices_reales() {
    // x²+1: sin raíces reales
    let p = ip(&[1, 0, 1]);
    assert_eq!(sturm_count(&p, &dy(-100), &dy(100)), 0);
}

#[test]
fn conteo_dos_raices_simples() {
    // (x-1)(x-2) = x²-3x+2
    let p = ip(&[2, -3, 1]);
    assert_eq!(sturm_count(&p, &dy(-10), &dy(10)), 2);
    assert_eq!(sturm_count(&p, &dy(0), &dy(3)), 2);
    // (1.5, 2.5]: sólo la raíz 2
    assert_eq!(sturm_count(&p, &half_dy(3), &half_dy(5)), 1);
    // (-10, 1.5]: sólo la raíz 1
    assert_eq!(sturm_count(&p, &dy(-10), &half_dy(3)), 1);
    // intervalo sin raíces
    assert_eq!(sturm_count(&p, &dy(3), &dy(10)), 0);
}

#[test]
fn conteo_raiz_multiple_via_squarefree() {
    // (x-1)²(x-2): squarefree_part = (x-1)(x-2), 2 raíces simples
    let p = ip(&[-2, 5, -4, 1]);
    let sf = p.squarefree_part();
    assert_eq!(sturm_count(&sf, &dy(-10), &dy(10)), 2);
    // raíz triple (x-1)^3: squarefree ⇒ (x-1), 1 raíz
    let cube = ip(&[-1, 3, -3, 1]);
    assert_eq!(sturm_count(&cube.squarefree_part(), &dy(-10), &dy(10)), 1);
}

#[test]
fn conteo_cinco_raices_enteras_consecutivas() {
    // (x+2)(x+1)x(x-1)(x-2) = x^5 - 5x^3 + 4x
    let p = ip(&[0, 4, 0, -5, 0, 1]);
    assert_eq!(sturm_count(&p, &dy(-100), &dy(100)), 5);
    // corte en −0.5 (no es raíz): dos raíces a la izquierda (−2,−1)…
    assert_eq!(sturm_count(&p, &dy(-100), &half_dy(-1)), 2);
    // …y tres a la derecha (0,1,2)
    assert_eq!(sturm_count(&p, &half_dy(-1), &dy(100)), 3);
}

// ---------- sturm_isolate: conteo y disjunción ----------

fn oracle_rational_roots(p: &IntPoly, roots: &[BigRational]) {
    let isolated = sturm_isolate(p);
    assert_eq!(isolated.len(), roots.len(), "cantidad de raíces aisladas");
    // los intervalos aislados son disjuntos entre sí (ordenamos por lo()).
    let mut ivs: Vec<&DyInterval> = isolated.iter().map(|r| &r.interval).collect();
    ivs.sort_by(|a, b| a.lo().cmp(b.lo()));
    for w in ivs.windows(2) {
        assert!(w[0].hi() <= w[1].lo(), "intervalos aislados se solapan");
    }
    // cada raíz esperada cae en EXACTAMENTE un intervalo aislado.
    for q in roots {
        let hits = isolated
            .iter()
            .filter(|r| r.cmp_rational(q) == std::cmp::Ordering::Equal)
            .count();
        assert_eq!(
            hits, 1,
            "la raíz {q} debe caer en exactamente un intervalo aislado"
        );
    }
}

#[test]
fn aislamiento_raices_enteras_simples() {
    // (x-1)(x-2)(x-3)
    let p = ip(&[-6, 11, -6, 1]);
    let roots: Vec<BigRational> = [1, 2, 3]
        .iter()
        .map(|&k| BigRational::from(BigInt::from(k)))
        .collect();
    oracle_rational_roots(&p, &roots);
}

#[test]
fn aislamiento_raiz_multiple_da_una_sola_vez() {
    // (x-1)²(x-2): sólo 2 raíces reales DISTINTAS tras squarefree
    let p = ip(&[-2, 5, -4, 1]);
    let roots = vec![
        BigRational::from(BigInt::from(1)),
        BigRational::from(BigInt::from(2)),
    ];
    oracle_rational_roots(&p, &roots);
}

#[test]
fn aislamiento_raices_cercanas() {
    // (2x-1)(2x-3) = 4x² - 8x + 3, raíces 1/2 y 3/2 (separadas por 1)
    let p = ip(&[3, -8, 4]);
    let roots = vec![
        BigRational::new(BigInt::from(1), BigInt::from(2)),
        BigRational::new(BigInt::from(3), BigInt::from(2)),
    ];
    oracle_rational_roots(&p, &roots);
}

#[test]
fn aislamiento_raices_muy_cercanas_requiere_subdivision() {
    // 10000x² - 300x + 2 = (100x-1)(100x-2), raíces 1/100 y 1/50
    // (separadas por sólo 1/100: fuerza varios niveles de bisección).
    let p = ip(&[2, -300, 10000]);
    let roots = vec![
        BigRational::new(BigInt::from(1), BigInt::from(100)),
        BigRational::new(BigInt::from(1), BigInt::from(50)),
    ];
    oracle_rational_roots(&p, &roots);
}

#[test]
fn aislamiento_sin_raices_reales_da_vacio() {
    let p = ip(&[1, 0, 1]); // x²+1
    assert!(sturm_isolate(&p).is_empty());
}

#[test]
fn aislamiento_constante_da_vacio() {
    assert!(sturm_isolate(&ip(&[7])).is_empty());
    assert!(sturm_isolate(&IntPoly::zero()).is_empty());
}

#[test]
fn aislamiento_cinco_raices() {
    // x^5 - 5x^3 + 4x = (x+2)(x+1)x(x-1)(x-2)
    let p = ip(&[0, 4, 0, -5, 0, 1]);
    let roots: Vec<BigRational> = [-2, -1, 0, 1, 2]
        .iter()
        .map(|&k| BigRational::from(BigInt::from(k)))
        .collect();
    oracle_rational_roots(&p, &roots);
}

// ---------- RealRoot::new: invariantes ----------

#[test]
fn real_root_new_ok_con_intervalo_valido() {
    let p = ip(&[2, -3, 1]); // (x-1)(x-2)
    // (1.5, 2.5]: la raíz 2 cae ESTRICTAMENTE adentro, ningún extremo es raíz
    let rr = RealRoot::new(p, DyInterval::new(half_dy(3), half_dy(5)))
        .expect("(1.5,2.5] aísla la raíz 2");
    assert_eq!(
        rr.cmp_rational(&BigRational::from(BigInt::from(2))),
        std::cmp::Ordering::Equal
    );
}

#[test]
fn real_root_new_rechaza_no_squarefree() {
    // (x-1)²(x-2): no squarefree
    let p = ip(&[-2, 5, -4, 1]);
    assert!(RealRoot::new(p, iv(-10, 10)).is_err());
}

#[test]
fn real_root_new_rechaza_no_primitivo() {
    // 2(x-1) = 2x-2: contenido 2, no primitivo
    let p = ip(&[-2, 2]);
    assert!(RealRoot::new(p, iv(0, 2)).is_err());
}

#[test]
fn real_root_new_rechaza_conteo_distinto_de_uno() {
    let p = ip(&[2, -3, 1]); // (x-1)(x-2)
    // (0,10] contiene DOS raíces (1 y 2)
    assert!(RealRoot::new(p.clone(), iv(0, 10)).is_err());
    // (5,10] no contiene ninguna
    assert!(RealRoot::new(p, iv(5, 10)).is_err());
}

#[test]
fn real_root_new_rechaza_extremo_en_raiz() {
    let p = ip(&[2, -3, 1]); // (x-1)(x-2), raíces 1 y 2
    // lo=1 es raíz exacta ⇒ inválido aunque el conteo "diera" 1
    let bad = DyInterval::new(dy(1), half_dy(5)); // (1, 2.5]
    assert!(RealRoot::new(p, bad).is_err());
}

// ---------- refine ----------

#[test]
fn refine_estrecha_sin_perder_la_raiz() {
    let p = ip(&[2, -3, 1]); // (x-1)(x-2)
    let mut rr = RealRoot::new(p, DyInterval::new(half_dy(3), half_dy(5))).unwrap();
    let before = rr.interval.clone();
    rr.refine(20);
    let after = rr.interval.clone();
    assert!(after.lo() >= before.lo());
    assert!(after.hi() <= before.hi());
    assert_eq!(
        rr.cmp_rational(&BigRational::from(BigInt::from(2))),
        std::cmp::Ordering::Equal
    );
}

#[test]
fn refine_encuentra_raiz_racional_exacta_sin_romper_invariante() {
    // raíz exacta en 1/2: 2x²-11x+5 = (2x-1)(x-5)
    let p = ip(&[5, -11, 2]);
    // (0,1]: la única raíz ahí es 1/2 (la otra, 5, queda afuera). El
    // primer punto medio de (0,1) es exactamente 1/2 ⇒ ejercita la
    // perturbación de "raíz exacta en el punto medio" de `refine`.
    let mut rr = RealRoot::new(p, iv(0, 1)).expect("(0,1] aísla la raíz 1/2");
    rr.refine(30);
    let one_half = BigRational::new(BigInt::from(1), BigInt::from(2));
    assert_eq!(rr.cmp_rational(&one_half), std::cmp::Ordering::Equal);
}

// ---------- cmp_rational ----------

#[test]
fn cmp_rational_ordena_contra_no_raices() {
    let p = ip(&[2, -3, 1]); // (x-1)(x-2)
    let rr = RealRoot::new(p, DyInterval::new(half_dy(3), half_dy(5))).unwrap(); // raíz = 2
    assert_eq!(
        rr.cmp_rational(&BigRational::from(BigInt::from(1))),
        std::cmp::Ordering::Greater
    );
    assert_eq!(
        rr.cmp_rational(&BigRational::from(BigInt::from(3))),
        std::cmp::Ordering::Less
    );
    let close = BigRational::new(BigInt::from(199), BigInt::from(100)); // 1.99
    assert_eq!(rr.cmp_rational(&close), std::cmp::Ordering::Greater);
}
