//! Tests de `algnum::poly` — aritmética exacta univariada sobre Z en
//! forma primitiva (contrato paso 3 §2.1). Identidades algebraicas, gcd
//! con factor común conocido, squarefree de una raíz doble y evaluación
//! (Horner) en puntos racionales, con oráculo independiente en
//! `BigRational` para la vía diádica.

use fewdist::algnum::lll::{guess_minpoly, select_factor};
use fewdist::algnum::{AlgNum, IntPoly, NumberField};
use fewdist::dyadic::Dyadic;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn ip(c: &[i64]) -> IntPoly {
    IntPoly::from_i64(c)
}

/// Oráculo: valor exacto de un diádico como racional.
fn dy_to_rat(d: &Dyadic) -> BigRational {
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

/// PRNG determinista chiquito (xorshift), sin deps (estilo dyadic_tests).
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    /// Polinomio de grado `< maxlen` con coeficientes chicos (líder ≠ 0).
    fn poly(&mut self, maxlen: usize) -> IntPoly {
        let len = 1 + (self.next() as usize % maxlen);
        let mut v: Vec<i64> = (0..len)
            .map(|_| (self.next() % 11) as i64 - 5)
            .collect();
        if *v.last().unwrap() == 0 {
            *v.last_mut().unwrap() = 3;
        }
        ip(&v)
    }
}

// ---------- construcción, grado, normalización ----------

#[test]
fn construccion_normaliza_ceros_de_cola() {
    let p = IntPoly::new(vec![BigInt::from(1), BigInt::from(0), BigInt::from(0)]);
    assert_eq!(p.coeffs, vec![BigInt::from(1)]);
    assert_eq!(p.degree(), 0);
    assert!(!p.is_zero());

    let z = ip(&[0, 0, 0]);
    assert!(z.is_zero());
    assert_eq!(z.degree(), 0);
    assert_eq!(z.coeffs.len(), 0);
}

// ---------- identidades algebraicas ----------

#[test]
fn suma_conmutativa_y_asociativa() {
    let a = ip(&[1, -2, 3]);
    let b = ip(&[0, 5, -1, 4]);
    let c = ip(&[7, 0, 0, 0, 2]);
    assert_eq!(a.add(&b), b.add(&a));
    assert_eq!(a.add(&b).add(&c), a.add(&b.add(&c)));
}

#[test]
fn resta_es_inversa_de_suma() {
    let a = ip(&[3, 0, -7, 2]);
    let b = ip(&[1, 4, 2]);
    assert_eq!(a.add(&b).sub(&b), a);
    assert!(a.sub(&a).is_zero());
}

#[test]
fn producto_conmutativo_y_distributivo() {
    let a = ip(&[2, -1, 3]);
    let b = ip(&[1, 4]);
    let c = ip(&[-2, 0, 5]);
    assert_eq!(a.mul(&b), b.mul(&a));
    // a·(b+c) = a·b + a·c
    assert_eq!(a.mul(&b.add(&c)), a.mul(&b).add(&a.mul(&c)));
    // grado del producto = suma de grados
    assert_eq!(a.mul(&b).degree(), a.degree() + b.degree());
}

#[test]
fn producto_por_cero_es_cero() {
    let a = ip(&[2, -1, 3]);
    assert!(a.mul(&IntPoly::zero()).is_zero());
}

// ---------- pseudo-división ----------

fn check_pseudo_divrem(f: &IntPoly, g: &IntPoly) {
    let (q, r) = f.pseudo_divrem(g);
    // deg r < deg g (o r == 0)
    assert!(r.is_zero() || r.degree() < g.degree());
    // lc(g)^(deg f − deg g + 1) · f = q·g + r
    let e = (f.degree() as i64 - g.degree() as i64 + 1).max(0) as u32;
    let lc = g.coeffs.last().unwrap().clone();
    let mut factor = BigInt::from(1);
    for _ in 0..e {
        factor *= &lc;
    }
    let lhs = IntPoly::new(f.coeffs.iter().map(|c| c * &factor).collect::<Vec<_>>());
    assert_eq!(lhs, q.mul(g).add(&r), "identidad de pseudo-división");
}

#[test]
fn pseudo_divrem_identidad_casos_fijos() {
    check_pseudo_divrem(&ip(&[2, -3, 1]), &ip(&[-1, 1])); // x²-3x+2 ÷ x-1
    check_pseudo_divrem(&ip(&[1, 0, 0, 1]), &ip(&[1, 1])); // x³+1 ÷ x+1
    check_pseudo_divrem(&ip(&[5, 4, 3, 2, 7]), &ip(&[-2, 3]));
    // deg f < deg g ⇒ q = 0, r = f
    let (q, r) = ip(&[1, 2]).pseudo_divrem(&ip(&[0, 0, 1]));
    assert!(q.is_zero());
    assert_eq!(r, ip(&[1, 2]));
}

#[test]
fn pseudo_divrem_identidad_aleatoria() {
    let mut rng = Rng(0x1234_5678);
    for _ in 0..200 {
        let f = rng.poly(6);
        let g = rng.poly(5);
        check_pseudo_divrem(&f, &g);
    }
}

// ---------- división exacta ----------

#[test]
fn division_exacta_recupera_factores() {
    let a = ip(&[1, 2, 3]); // 3x²+2x+1
    let b = ip(&[-1, 1]); // x-1
    let prod = a.mul(&b);
    assert_eq!(prod.exact_div(&b).unwrap(), a);
    assert_eq!(prod.exact_div(&a).unwrap(), b);
}

#[test]
fn division_exacta_none_si_no_divide() {
    // 3x²+2x+1 en x=1 vale 6 ≠ 0 ⇒ no divisible por x-1
    assert!(ip(&[1, 2, 3]).exact_div(&ip(&[-1, 1])).is_none());
    // cero ÷ cualquiera = cero
    assert!(IntPoly::zero().exact_div(&ip(&[1, 1])).unwrap().is_zero());
}

// ---------- contenido y parte primitiva ----------

#[test]
fn contenido_y_parte_primitiva() {
    let p = ip(&[4, -6, 2]); // 2·(2 - 3x + x²)
    assert_eq!(p.content(), BigInt::from(2));
    assert_eq!(p.primitive_part(), ip(&[2, -3, 1]));
    // normaliza signo del líder a positivo
    let q = ip(&[-2, 3, -1]); // −(x²-3x+2)
    assert_eq!(q.content(), BigInt::from(1));
    assert_eq!(q.primitive_part(), ip(&[2, -3, 1]));
    // contenido del cero = 0
    assert_eq!(IntPoly::zero().content(), BigInt::from(0));
}

// ---------- derivada ----------

#[test]
fn derivada() {
    assert_eq!(ip(&[2, -3, 1]).derivative(), ip(&[-3, 2])); // (x²-3x+2)' = 2x-3
    assert!(ip(&[7]).derivative().is_zero()); // constante
    assert!(IntPoly::zero().derivative().is_zero());
}

// ---------- gcd ----------

#[test]
fn gcd_factor_comun_conocido() {
    // p = (x-1)(x-2), q = (x-1)(x-3) ⇒ gcd = x-1
    let p = ip(&[2, -3, 1]);
    let q = ip(&[3, -4, 1]);
    assert_eq!(p.gcd(&q), ip(&[-1, 1]));
    // insensible a factores enteros de escala y al orden
    let p2 = ip(&[4, -6, 2]);
    let q3 = ip(&[9, -12, 3]);
    assert_eq!(p2.gcd(&q3), ip(&[-1, 1]));
    assert_eq!(q.gcd(&p), ip(&[-1, 1]));
}

#[test]
fn gcd_coprimos_es_uno() {
    // x-1 y x-2 coprimos ⇒ gcd = 1
    assert_eq!(ip(&[-1, 1]).gcd(&ip(&[-2, 1])), ip(&[1]));
    // gcd con constante ⇒ 1
    assert_eq!(ip(&[2, -3, 1]).gcd(&ip(&[5])), ip(&[1]));
    // gcd(0,0) = 0 ; gcd(p,0) = primitive(p)
    assert!(IntPoly::zero().gcd(&IntPoly::zero()).is_zero());
    assert_eq!(ip(&[4, -6, 2]).gcd(&IntPoly::zero()), ip(&[2, -3, 1]));
}

// ---------- squarefree ----------

#[test]
fn squarefree_de_raiz_doble() {
    // p = (x-1)²(x-2) ⇒ squarefree = (x-1)(x-2) = x²-3x+2
    let p = ip(&[-2, 5, -4, 1]);
    assert_eq!(p.squarefree_part(), ip(&[2, -3, 1]));
    // ya squarefree ⇒ se devuelve primitivo (igual salvo escala/signo)
    let q = ip(&[2, -3, 1]);
    assert_eq!(q.squarefree_part(), q);
    // raíz triple: (x-1)³ ⇒ squarefree = x-1
    let cube = ip(&[-1, 3, -3, 1]);
    assert_eq!(cube.squarefree_part(), ip(&[-1, 1]));
    // constante ⇒ 1
    assert_eq!(ip(&[7]).squarefree_part(), ip(&[1]));
}

// ---------- evaluación ----------

#[test]
fn eval_rational_en_puntos() {
    let p = ip(&[2, -3, 1]); // x²-3x+2
    assert_eq!(
        p.eval_rational(&BigRational::from(BigInt::from(5))),
        BigRational::from(BigInt::from(12))
    );
    // en x = 1/2 ⇒ 3/4
    let half = BigRational::new(BigInt::from(1), BigInt::from(2));
    assert_eq!(
        p.eval_rational(&half),
        BigRational::new(BigInt::from(3), BigInt::from(4))
    );
    // raíces exactas
    assert!(p.eval_rational(&BigRational::from(BigInt::from(1))).is_zero());
    assert!(p.eval_rational(&BigRational::from(BigInt::from(2))).is_zero());
}

#[test]
fn eval_dyadic_coincide_con_racional() {
    let mut rng = Rng(0xdead_beef);
    for _ in 0..100 {
        let p = rng.poly(6);
        // punto diádico k/2^d con k, d chicos
        let k = (rng.next() % 41) as i64 - 20;
        let d = (rng.next() % 5) as u32;
        let x = Dyadic::from_ratio_pow2(k, d);
        let got = dy_to_rat(&p.eval_dyadic(&x));
        let want = p.eval_rational(&dy_to_rat(&x));
        assert_eq!(got, want, "eval_dyadic vs eval_rational");
    }
}

// ---------- algnum::field — Q[t]/(p): aritmética de cuerpo (contrato §2.3) ----------

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// Construye el cuerpo `Q[t]/(p)` anclado en la ÚNICA raíz real de `p`
/// (ya squarefree/irreducible en todos los casos de este archivo) que
/// cae estrictamente en `(lo, hi)` — sin flotantes: `sturm_isolate` +
/// `RealRoot::cmp_rational` (exacto) filtran el intervalo correcto.
fn field_with_root_in(p: IntPoly, lo: BigRational, hi: BigRational) -> NumberField {
    let roots = fewdist::algnum::sturm_isolate(&p);
    let root = roots
        .into_iter()
        .find(|r| {
            r.cmp_rational(&lo) == std::cmp::Ordering::Greater
                && r.cmp_rational(&hi) == std::cmp::Ordering::Less
        })
        .expect("raíz esperada en el rango dado");
    NumberField::new(p, root.interval.clone()).expect("p ya squarefree por construcción")
}

/// Identidades de cuerpo genéricas (conmutatividad, asociatividad,
/// distributividad, neutros, inverso aditivo) para tres elementos
/// arbitrarios `a, b, c` de `field`. Común a todos los casos de §2.3.
fn check_field_axioms(field: &NumberField, a: &AlgNum, b: &AlgNum, c: &AlgNum) {
    let zero = field.from_rational(BigRational::zero());
    let one = field.from_rational(BigRational::one());

    assert_eq!(field.add(a, b), field.add(b, a), "suma conmutativa");
    assert_eq!(
        field.add(&field.add(a, b), c),
        field.add(a, &field.add(b, c)),
        "suma asociativa"
    );
    assert_eq!(field.add(a, &zero), *a, "neutro aditivo");
    assert_eq!(field.sub(a, a), zero, "a - a = 0");
    assert_eq!(field.add(a, &field.neg(a)), zero, "inverso aditivo");

    assert_eq!(field.mul(a, b), field.mul(b, a), "producto conmutativo");
    assert_eq!(
        field.mul(&field.mul(a, b), c),
        field.mul(a, &field.mul(b, c)),
        "producto asociativo"
    );
    assert_eq!(field.mul(a, &one), *a, "neutro multiplicativo");
    assert_eq!(
        field.mul(a, &field.add(b, c)),
        field.add(&field.mul(a, b), &field.mul(a, c)),
        "distributiva"
    );

    // inverso multiplicativo (a, b, c se toman siempre ≠ 0 en los tests)
    for x in [a, b, c] {
        if x.coeffs.iter().any(|k| !k.is_zero()) {
            let inv = field.inv(x).expect("x ≠ 0 ⇒ inv exacto (gcd trivial)");
            assert_eq!(field.mul(x, &inv), one, "x * inv(x) = 1");
        }
    }
}

#[test]
fn field_rationals_caso_uniforme() {
    let q = NumberField::rationals();
    assert_eq!(q.degree(), 1);
    let a = q.from_rational(rat(3, 2));
    let b = q.from_rational(rat(-1, 4));
    assert_eq!(q.add(&a, &b), q.from_rational(rat(5, 4)));
    assert_eq!(q.mul(&a, &b), q.from_rational(rat(-3, 8)));
    let inv_a = q.inv(&a).unwrap();
    assert_eq!(inv_a, q.from_rational(rat(2, 3)));
    assert_eq!(
        q.mul(&a, &inv_a),
        q.from_rational(BigRational::one())
    );
}

#[test]
fn field_sqrt2() {
    // p = t^2 - 2, raíz positiva en (1, 2): α = √2.
    let field = field_with_root_in(IntPoly::from_i64(&[-2, 0, 1]), rat(1, 1), rat(2, 1));
    assert_eq!(field.degree(), 2);
    let alpha = field.gen();
    let two = field.from_rational(BigRational::from(BigInt::from(2)));
    // α² = 2
    assert_eq!(field.mul(&alpha, &alpha), two);
    // 1/α = α/2
    let inv_alpha = field.inv(&alpha).unwrap();
    assert_eq!(inv_alpha, field.mul_rat(&alpha, &rat(1, 2)));
    assert_eq!(field.mul(&alpha, &inv_alpha), field.from_rational(BigRational::one()));
    // potencias: α^4 = 4
    assert_eq!(
        field.pow(&alpha, 4),
        field.from_rational(BigRational::from(BigInt::from(4)))
    );
    let b = field.add(&alpha, &field.from_rational(BigRational::one()));
    let c = field.sub(&two, &alpha);
    check_field_axioms(&field, &alpha, &b, &c);
}

#[test]
fn field_razon_aurea() {
    // p = t^2 - t - 1, raíz en (1, 2): φ = (1+√5)/2.
    let field = field_with_root_in(IntPoly::from_i64(&[-1, -1, 1]), rat(1, 1), rat(2, 1));
    let phi = field.gen();
    let one = field.from_rational(BigRational::one());
    // φ² = φ + 1
    assert_eq!(field.mul(&phi, &phi), field.add(&phi, &one));
    // 1/φ = φ - 1
    let inv_phi = field.inv(&phi).unwrap();
    assert_eq!(inv_phi, field.sub(&phi, &one));
    assert_eq!(field.mul(&phi, &inv_phi), one);
    let b = field.mul_rat(&phi, &rat(2, 1));
    let c = field.sub(&phi, &one);
    check_field_axioms(&field, &phi, &b, &c);
}

#[test]
fn field_sqrt3() {
    // p = t^2 - 3, raíz positiva en (1, 2): α = √3.
    let field = field_with_root_in(IntPoly::from_i64(&[-3, 0, 1]), rat(1, 1), rat(2, 1));
    let alpha = field.gen();
    let three = field.from_rational(BigRational::from(BigInt::from(3)));
    assert_eq!(field.mul(&alpha, &alpha), three);
    let inv_alpha = field.inv(&alpha).unwrap();
    assert_eq!(inv_alpha, field.mul_rat(&alpha, &rat(1, 3)));
    assert_eq!(field.mul(&alpha, &inv_alpha), field.from_rational(BigRational::one()));
    let b = field.add(&alpha, &three);
    let c = field.mul_rat(&alpha, &rat(-2, 1));
    check_field_axioms(&field, &alpha, &b, &c);
}

#[test]
fn field_sqrt5() {
    // p = t^2 - 5, raíz positiva en (2, 3): α = √5.
    let field = field_with_root_in(IntPoly::from_i64(&[-5, 0, 1]), rat(2, 1), rat(3, 1));
    let alpha = field.gen();
    let five = field.from_rational(BigRational::from(BigInt::from(5)));
    assert_eq!(field.mul(&alpha, &alpha), five);
    let inv_alpha = field.inv(&alpha).unwrap();
    assert_eq!(inv_alpha, field.mul_rat(&alpha, &rat(1, 5)));
    assert_eq!(field.mul(&alpha, &inv_alpha), field.from_rational(BigRational::one()));
    let b = field.sub(&five, &alpha);
    let c = field.mul_rat(&alpha, &rat(3, 1));
    check_field_axioms(&field, &alpha, &b, &c);
}

#[test]
fn field_cubico_n8_2cos_pi_7() {
    // p = t^3 + t^2 - 2t - 1 (cuerpo del caso n=8, contrato: "Q(2cos(pi/7))"),
    // raíz real en (1, 2).
    let field = field_with_root_in(IntPoly::from_i64(&[-1, -2, 1, 1]), rat(1, 1), rat(2, 1));
    assert_eq!(field.degree(), 3);
    let alpha = field.gen();
    let one = field.from_rational(BigRational::one());
    let two = field.from_rational(BigRational::from(BigInt::from(2)));

    // α³ + α² - 2α - 1 = 0  ⟺  α³ = -α² + 2α + 1
    let alpha2 = field.mul(&alpha, &alpha);
    let alpha3 = field.mul(&alpha2, &alpha);
    let rhs = field.add(&field.add(&field.neg(&alpha2), &field.mul_rat(&alpha, &rat(2, 1))), &one);
    assert_eq!(alpha3, rhs, "minpoly satisfecho exactamente por α");

    // inverso de α (no trivial: gcd(α, p) = 1 porque p es irreducible)
    let inv_alpha = field.inv(&alpha).unwrap();
    assert_eq!(field.mul(&alpha, &inv_alpha), one);

    // inverso de un elemento no-generador: a = α + 1
    let a = field.add(&alpha, &one);
    let inv_a = field.inv(&a).unwrap();
    assert_eq!(field.mul(&a, &inv_a), one);

    let b = field.sub(&alpha2, &two);
    check_field_axioms(&field, &alpha, &a, &b);
}

#[test]
#[should_panic(expected = "representante cero literal")]
fn field_inv_de_cero_panickea() {
    let field = field_with_root_in(IntPoly::from_i64(&[-2, 0, 1]), rat(1, 1), rat(2, 1));
    let zero = field.from_rational(BigRational::zero());
    let _ = field.inv(&zero);
}

#[test]
fn field_new_rechaza_no_squarefree() {
    // (t-1)^2 = t^2 - 2t + 1: no squarefree ⇒ Err(NotSquarefree).
    let p = IntPoly::from_i64(&[1, -2, 1]);
    let interval = fewdist::dyadic::DyInterval::new(Dyadic::from_int(0), Dyadic::from_int(3));
    let err = NumberField::new(p, interval).unwrap_err();
    assert!(matches!(err, fewdist::algnum::AlgError::NotSquarefree));
}

// ---------- algnum::lll — adivinador de minpoly (contrato §2.6) ----------

/// Aproximación diádica EXACTA (sin flotantes) de la raíz real de `p` que
/// cae en `(lo, hi)`: aísla por Sturm, refina `bits` y toma el punto medio
/// diádico del intervalo. Es la entrada numérica de `guess_minpoly` (que
/// debe recuperar el minpoly SÓLO a partir de este número).
fn approx_root(p: &IntPoly, lo: i64, hi: i64, bits: u32) -> Dyadic {
    let mut root = fewdist::algnum::sturm_isolate(p)
        .into_iter()
        .find(|r| {
            r.cmp_rational(&rat(lo, 1)) == std::cmp::Ordering::Greater
                && r.cmp_rational(&rat(hi, 1)) == std::cmp::Ordering::Less
        })
        .expect("raíz real esperada en el rango");
    root.refine(bits);
    let lo_d = root.interval.lo();
    let hi_d = root.interval.hi();
    let sum = lo_d.add(hi_d);
    // (lo + hi) / 2, exacto: bajar el exponente en 1.
    Dyadic::new(sum.mantissa().clone(), sum.exp() - 1)
}

/// `guess_minpoly` recupera el minpoly primitivo (líder > 0) de una raíz
/// dada su aproximación diádica de alta precisión.
fn check_guess(minpoly: &[i64], lo: i64, hi: i64) {
    let p = ip(minpoly);
    let approx = approx_root(&p, lo, hi, 160);
    let guess = guess_minpoly(&approx, 6, 160, 24)
        .expect("debe recuperar un candidato");
    assert_eq!(guess, p, "minpoly recuperado = {minpoly:?}");
}

#[test]
fn guess_sqrt2() {
    check_guess(&[-2, 0, 1], 1, 2); // t^2 - 2
}

#[test]
fn guess_razon_aurea() {
    check_guess(&[-1, -1, 1], 1, 2); // t^2 - t - 1, φ = (1+√5)/2
}

#[test]
fn guess_2cos_pi_7() {
    check_guess(&[-1, -2, 1, 1], 1, 2); // t^3 + t^2 - 2t - 1
}

#[test]
fn guess_sqrt3() {
    check_guess(&[-3, 0, 1], 1, 2); // t^2 - 3
}

#[test]
fn guess_sqrt5() {
    check_guess(&[-5, 0, 1], 2, 3); // t^2 - 5
}

#[test]
fn guess_none_si_grado_insuficiente() {
    // √2 no es racional: con max_deg = 1 no hay relación entera de altura
    // chica ⇒ None (ningún candidato anula la aproximación).
    let p = ip(&[-2, 0, 1]);
    let approx = approx_root(&p, 1, 2, 160);
    assert!(guess_minpoly(&approx, 1, 160, 24).is_none());
}

#[test]
fn select_factor_elige_el_que_anula() {
    // p = (t^2 - 2)(t - 5) = t^3 - 5t^2 - 2t + 10, factoriza.
    let cuad = ip(&[-2, 0, 1]);
    let lin = ip(&[-5, 1]);
    let comp = cuad.mul(&lin);

    // aproximación de √2 ⇒ se resuelve al factor cuadrático.
    let approx_sqrt2 = approx_root(&cuad, 1, 2, 128);
    assert_eq!(select_factor(&comp, &approx_sqrt2), cuad);

    // aproximación de 5 ⇒ se resuelve al factor lineal.
    let approx_5 = Dyadic::from_int(5);
    assert_eq!(select_factor(&comp, &approx_5), lin);
}

#[test]
fn guess_resuelve_candidato_compuesto() {
    // guess_minpoly de √2 con cota de grado alta: aunque el retículo
    // proponga un múltiplo/compuesto, la irreducibilidad práctica lo
    // resuelve al factor que anula la aproximación (t^2 - 2).
    let p = ip(&[-2, 0, 1]);
    let approx = approx_root(&p, 1, 2, 200);
    let guess = guess_minpoly(&approx, 8, 200, 28).expect("candidato");
    assert_eq!(guess, p);
}

// ---------- integración cruzada: adivinar → construir cuerpo → signo ----------

#[test]
fn integracion_guess_field_sign_sqrt2() {
    let p = ip(&[-2, 0, 1]);
    let approx = approx_root(&p, 1, 2, 160);
    let mp = guess_minpoly(&approx, 6, 160, 24).unwrap();

    let field = field_with_root_in(mp, rat(1, 1), rat(2, 1));
    let alpha = field.gen();
    let one = field.from_rational(BigRational::one());
    let two = field.from_rational(BigRational::from(BigInt::from(2)));

    // α² = 2 exacto en el cuerpo recuperado.
    assert!(field.is_zero(&field.sub(&field.mul(&alpha, &alpha), &two)));
    // signos exactos: α > 0, α - 1 > 0, α - 2 < 0.
    assert_eq!(field.sign(&alpha), 1);
    assert_eq!(field.sign(&field.sub(&alpha, &one)), 1);
    assert_eq!(field.sign(&field.sub(&alpha, &two)), -1);
}

#[test]
fn integracion_guess_field_sign_cubico() {
    // 2cos(pi/7): recuperar minpoly, construir cuerpo, decidir signo.
    let p = ip(&[-1, -2, 1, 1]);
    let approx = approx_root(&p, 1, 2, 192);
    let mp = guess_minpoly(&approx, 6, 192, 24).unwrap();
    assert_eq!(mp, p);

    let field = field_with_root_in(mp, rat(1, 1), rat(2, 1));
    let alpha = field.gen();
    // α ∈ (1, 2): α - 1 > 0, 2 - α > 0.
    let one = field.from_rational(BigRational::one());
    let two = field.from_rational(BigRational::from(BigInt::from(2)));
    assert_eq!(field.sign(&field.sub(&alpha, &one)), 1);
    assert_eq!(field.sign(&field.sub(&two, &alpha)), 1);
    // minpoly satisfecho: α³ + α² - 2α - 1 = 0.
    let a2 = field.mul(&alpha, &alpha);
    let a3 = field.mul(&a2, &alpha);
    let val = field.add(
        &field.sub(&field.add(&a3, &a2), &field.mul_rat(&alpha, &rat(2, 1))),
        &field.neg(&one),
    );
    assert!(field.is_zero(&val));
}
