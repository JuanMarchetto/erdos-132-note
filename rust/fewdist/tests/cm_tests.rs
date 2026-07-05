//! Tests de los polinomios de Cayley–Menger (`cm`), con oráculo
//! independiente: determinante racional exacto (eliminación sin
//! divisiones sobre `BigRational`) de la matriz CM numérica.

use fewdist::cm::{cm3, cm4, cm_system, Poly};
use fewdist::colorgraph::{Coloring, MAX_S};
use fewdist::dyadic::{DyInterval, Dyadic};
use fewdist::known::{e8_configs, e9_configs};
use num_bigint::BigInt;
use num_rational::BigRational;

/// Determinante exacto por eliminación de Gauss sobre BigRational.
fn det_rational(mut m: Vec<Vec<BigRational>>) -> BigRational {
    let n = m.len();
    let zero = BigRational::from(BigInt::from(0));
    let mut det = BigRational::from(BigInt::from(1));
    #[allow(clippy::needless_range_loop)]
    for col in 0..n {
        let pivot = (col..n).find(|&r| m[r][col] != zero);
        let Some(p) = pivot else {
            return zero;
        };
        if p != col {
            m.swap(p, col);
            det = -det;
        }
        det *= m[col][col].clone();
        let inv = m[col][col].clone();
        for r in (col + 1)..n {
            let f = m[r][col].clone() / inv.clone();
            for c in col..n {
                let sub = f.clone() * m[col][c].clone();
                m[r][c] -= sub;
            }
        }
    }
    det
}

/// Matriz CM numérica de k puntos con distancias² `d2[i][j]`.
fn cm_matrix(k: usize, d2: &dyn Fn(usize, usize) -> i64) -> Vec<Vec<BigRational>> {
    let dim = k + 1;
    let mut m = vec![vec![BigRational::from(BigInt::from(0)); dim]; dim];
    #[allow(clippy::needless_range_loop)]
    for j in 1..dim {
        m[0][j] = BigRational::from(BigInt::from(1));
        m[j][0] = BigRational::from(BigInt::from(1));
    }
    #[allow(clippy::needless_range_loop)]
    for i in 1..dim {
        for j in 1..dim {
            if i != j {
                m[i][j] = BigRational::from(BigInt::from(d2(i - 1, j - 1)));
            }
        }
    }
    m
}

/// PRNG determinista.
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
}

/// Coloring aleatorio de Kₙ con ≤ s colores (no necesariamente canónico).
fn random_coloring(rng: &mut Rng, n: usize, s: u8) -> Coloring {
    let m = n * (n - 1) / 2;
    let v: Vec<u8> = (0..m).map(|_| (rng.next() % s as u64) as u8).collect();
    Coloring::from_vec(n, v)
}

#[test]
fn cm3_is_heron_form() {
    // colores distintos (0,1,2): 2(ab+bc+ca) − a² − b² − c²
    let g = Coloring::from_vec(3, vec![0, 1, 2]);
    let p = cm3(&g, [0, 1, 2]);
    assert_eq!(p.degree(), 2);
    // evaluación en (3,4,5): 2(12+20+15) − 9 − 16 − 25 = 44
    assert_eq!(p.eval_at_ints(&[3, 4, 5]), 44);
    // triángulo 3-4-5 al cuadrado imposible (25 > (√3+√4)²? no: acá las
    // VARIABLES son distancias²: y=(1,1,4) viola: 2(1+4+4)−1−1−16 = 0
    // (degenerado: 1+1=2 = lado 2)
    assert_eq!(p.eval_at_ints(&[1, 1, 4]), 0);
    // violación estricta: (1,1,9) → 2(1+9+9)−1−1−81 = -45
    assert_eq!(p.eval_at_ints(&[1, 1, 9]), -45);
}

#[test]
fn cm4_matches_rational_determinant_oracle() {
    let mut rng = Rng(0xE11);
    for _ in 0..200 {
        let n = 4 + (rng.next() % 3) as usize; // 4..6
        let s = 2 + (rng.next() % 4) as u8; // 2..5
        let g = random_coloring(&mut rng, n, s);
        // valores enteros aleatorios chicos para las variables
        let y: Vec<i64> = (0..MAX_S).map(|_| 1 + (rng.next() % 12) as i64).collect();
        // cuádrupla aleatoria
        let mut q = [0usize; 4];
        let mut pool: Vec<usize> = (0..n).collect();
        for slot in q.iter_mut() {
            let i = (rng.next() % pool.len() as u64) as usize;
            *slot = pool.swap_remove(i);
        }
        let p = cm4(&g, q);
        let oracle = det_rational(cm_matrix(4, &|i, j| y[g.color(q[i], q[j]) as usize]));
        assert_eq!(
            BigRational::from(BigInt::from(p.eval_at_ints(&y))),
            oracle,
            "cm4 != det oracle"
        );
        assert!(p.is_zero() || p.degree() == 3, "CM4 no homogéneo cúbico");
    }
}

#[test]
fn cm3_matches_rational_determinant_oracle_negated() {
    let mut rng = Rng(0xC33C);
    for _ in 0..200 {
        let g = random_coloring(&mut rng, 3, 3);
        let y: Vec<i64> = (0..MAX_S).map(|_| 1 + (rng.next() % 9) as i64).collect();
        let p = cm3(&g, [0, 1, 2]);
        let oracle = det_rational(cm_matrix(3, &|i, j| y[g.color(i, j) as usize]));
        assert_eq!(
            BigRational::from(BigInt::from(-p.eval_at_ints(&y))),
            oracle,
            "cm3 != -det oracle"
        );
    }
}

#[test]
fn cm4_vanishes_on_planar_configs() {
    // Configs realizables en R² con distancias² enteras (retícula
    // triangular vía known::e8/e9): CM₄ = 0 en el vector de distancias²
    // reales para TODA cuádrupla. Usamos el cuadrado unitario y
    // configs de retícula de known (perfil entero implícito).
    // Cuadrado unitario: lados y2=1, diagonales y1=2 (color 0 = mayor).
    // Coloring de K4 con vec [d(1,0), d(2,0), d(2,1), d(3,0), d(3,1), d(3,2)]
    // puntos: (0,0),(1,0),(1,1),(0,1): d²: 1,2,1,1,... construyamos:
    let sq = |a: (i64, i64), b: (i64, i64)| (a.0 - b.0).pow(2) + (a.1 - b.1).pow(2);
    let pts = [(0i64, 0i64), (1, 0), (1, 1), (0, 1)];
    let mut d2 = Vec::new();
    for i in 1..4 {
        for j in 0..i {
            d2.push(sq(pts[i], pts[j]));
        }
    }
    // clases: 2 (diagonal) → 0, 1 (lado) → 1
    let v: Vec<u8> = d2.iter().map(|&x| if x == 2 { 0 } else { 1 }).collect();
    let g = Coloring::from_vec(4, v);
    let p = cm4(&g, [0, 1, 2, 3]);
    assert_eq!(p.eval_at_ints(&[2, 1, 0, 0, 0, 0, 0, 0]), 0);
    // tetraedro regular (y=1 uniforme) NO plano: 288·V² = 4·y³
    let mono = Coloring::from_vec(4, vec![0; 6]);
    let t = cm4(&mono, [0, 1, 2, 3]);
    assert_eq!(t.eval_at_ints(&[1, 0, 0, 0, 0, 0, 0, 0]), 4);
    assert_eq!(t.eval_at_ints(&[3, 0, 0, 0, 0, 0, 0, 0]), 4 * 27);
}

#[test]
fn eval_dyadic_contains_exact_values() {
    // la extensión de intervalos contiene el valor exacto en cualquier
    // punto de la caja (probamos endpoints y punto medio racional
    // diádico)
    let mut rng = Rng(0xD1AD1C);
    for _ in 0..50 {
        let g = random_coloring(&mut rng, 5, 4);
        let p = cm4(&g, [0, 1, 2, 4]);
        // caja [k/8, (k+2)/8] por variable
        let cell: Vec<DyInterval> = (0..4)
            .map(|_| {
                let k = (rng.next() % 6) as i64;
                DyInterval::new(Dyadic::from_ratio_pow2(k, 3), Dyadic::from_ratio_pow2(k + 2, 3))
            })
            .collect();
        let iv = p.eval_dyadic(&cell);
        // muestreo: 16 esquinas + centro, evaluadas EXACTO vía
        // eval_at_ints con el truco de homogeneidad: y_j = num_j / 8;
        // p(y) = p(num) / 8³ ⇒ signo y orden se preservan
        for corner in 0..16u32 {
            let y: Vec<i64> = (0..MAX_S)
                .map(|j| {
                    if j < 4 {
                        let take_hi = corner >> j & 1 == 1;
                        let d = if take_hi { cell[j].hi() } else { cell[j].lo() };
                        // num a escala 8 = valor · 8
                        let mut x = d.mantissa().clone();
                        let sh = d.exp() + 3;
                        assert!(sh >= 0);
                        x <<= sh as u64;
                        let s: BigInt = x;
                        i64::try_from(&s).unwrap()
                    } else {
                        0
                    }
                })
                .collect();
            let exact = p.eval_at_ints(&y); // = p(caja·8) = 8³·p(punto)
            let exact_dy = Dyadic::new(BigInt::from(exact), -9); // /8³
            assert!(
                *iv.lo() <= exact_dy && exact_dy <= *iv.hi(),
                "valor exacto fuera del intervalo"
            );
        }
    }
}

#[test]
fn cm_system_shape_and_dedup() {
    // sistema de un candidato conocido: E8/E9 dan nvars = 4
    for cfg in e8_configs().iter().chain(e9_configs().iter()) {
        let sys = cm_system(&cfg.coloring);
        assert_eq!(sys.nvars, 4, "{}", cfg.id);
        assert!(!sys.eqs.is_empty());
        // dedup: no hay polinomios repetidos
        let mut seen = std::collections::HashSet::new();
        for p in sys.eqs.iter().chain(sys.ges.iter()) {
            assert!(seen.insert(p.terms.clone()), "constraint duplicada");
        }
        // homogeneidad
        for p in &sys.eqs {
            assert_eq!(p.degree(), 3);
        }
        for p in &sys.ges {
            assert_eq!(p.degree(), 2);
        }
        // los CM del sistema se anulan/son ≥ 0 en el perfil real: eso
        // lo testea bnb_tests (soundness E3) vía cajas puntuales.
    }
    // triples monocromos se omiten: K3 monocromo → sistema vacío
    let mono3 = Coloring::from_vec(3, vec![0, 0, 0]);
    let sys = cm_system(&mono3);
    assert!(sys.ges.is_empty() && sys.eqs.is_empty());
}

#[test]
fn abs_coef_sum_bounds() {
    // guarda i128: las sumas de |coef| de CM3/CM4 de cualquier coloring
    // de ≤ 5 colores están acotadas (chequeo empírico del supuesto de
    // la guarda: ≤ ~2000)
    let mut rng = Rng(0xB07D);
    let mut max_sum = 0u64;
    for _ in 0..300 {
        let g = random_coloring(&mut rng, 6, 5);
        let sys = cm_system(&g);
        max_sum = max_sum.max(sys.max_abs_coef_sum());
    }
    assert!(max_sum > 0);
    assert!(max_sum < 2048, "Σ|coef| = {max_sum} rompe el presupuesto de la guarda");
}

#[test]
fn poly_eval_at_ints_smoke() {
    let g = Coloring::from_vec(3, vec![0, 1, 2]);
    let p: Poly = cm3(&g, [0, 1, 2]);
    assert_eq!(p.abs_coef_sum(), 9); // |2|·3 + |−1|·3
}
