//! `extend12` — descenso n=12 ∧ k=6 (E5, diseño `phase-c-design.md` §2.7;
//! contrato paso 3 §5).
//!
//! Un contraejemplo de la rama n=12 ∧ k=6 tiene perfil rígido `(1,13⁵)`,
//! diámetro `d = 1` ⇒ el borrado de un extremo `v` de la única arista de
//! diámetro deja un `K ∈ E₁₁(5)` (Lema 2 + Corolario B de `reduction.md`),
//! y el contraejemplo es una **extensión de un punto** de `K`. Este módulo
//! implementa esa extensión de forma COORDINATE-FREE: no reconstruye
//! coordenadas de `K`, sólo usa el coloring, el cuerpo `Q(α)` y las
//! distancias² exactas `y = y(α)` de la solución de la hoja.
//!
//! Para cada clase base `K` (perfil en ventana T2):
//!
//! 1. `a_c := target − m_c(K)` por COLOR (multiplicidades forzadas); chequeo
//!    `Σ a_c = |K| − 1` y `a_c ≥ 0` (redundante — el diseño lo garantiza).
//! 2. Backtracking sobre (socio de diámetro `u ∈ K`) × (asignación de las
//!    `|K|−1` aristas nuevas `(v,w)` a los colores viejos con multiplicidades
//!    exactamente `a_c`), con poda desde profundidad 3: cada 4-subconjunto
//!    `{v,a,b,c}` con `a,b,c` asignados (sin `u`) da `CM₄ = 0` como chequeo
//!    CERRADO en `Q(α)` (todos los valores conocidos) ⇒ `CM₄ ≠ 0` poda.
//! 3. Cuádruplas `{v,u,a,b}`: `CM₄` es **cuadrático en `z := |vu|²`**
//!    (la arista `{v,u}` recibe el color nuevo `s_used`, que sólo aparece
//!    ahí) ⇒ `A z² + B z + C = 0` con `A,B,C ∈ Q(α)`; raíces exactas en la
//!    torre cuadrática `Q(α)(√disc)` (`disc = B² − 4AC`); intersección entre
//!    cuádruplas ⇒ `z` único o vacío.
//! 4. Veredicto final: `z > max y_c` estricto (nuevo diámetro), perfil
//!    `(1, target^s)`, y el certificado char-poly de S–Ö Thm 11 sobre la
//!    matriz `M` de los `|K|+1` puntos en la torre (PSD ∧ rango ≤ 2 vía el
//!    signo exacto en `Q(α)(√disc)`).
//!
//! **Completitud** (Lema 2 + Corolario B, ya arbitrados en `reduction.md`):
//! todo contraejemplo de la rama produce al menos un `K` en ventana T2 con
//! algún `(u, asignación)` de esta enumeración; sólo se podan condiciones
//! necesarias EXACTAS ⇒ ninguna extensión válida se pierde. Esperado: 0
//! survivors.
//!
//! Sin flotantes en ningún camino de decisión: la torre `Q(α)(√disc)` se
//! representa con el par `(a, b)` sobre `Q(α)` (radicando `w` compartido) y
//! el signo es un caso-análisis exacto en `Q(α)` (`crate::algnum::sign`).

#![allow(dead_code)]

use crate::algnum::{AlgNum, IntPoly, NumberField};
use crate::cm::cm4;
use crate::colorgraph::{eidx, num_edges, Coloring};
use crate::dyadic::{Dyadic, DyInterval};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

// ───────────────────────── torre cuadrática Q(α)(√w) ────────────────────

/// `a + b·√w` con `a, b, w ∈ Q(α)`, `sign(w) ≥ 0` (invariante del
/// llamador). El radicando `w` es COMPARTIDO por todos los `QuadAn` de una
/// misma torre (mismo discriminante de cuádrupla); las operaciones binarias
/// exigen igualdad de `w`.
#[derive(Debug, Clone)]
pub struct QuadAn {
    pub a: AlgNum,
    pub b: AlgNum,
    pub w: AlgNum,
}

/// `a + 0·√w` (levanta un `AlgNum` a la torre con radicando `w`).
pub fn q_lift(field: &NumberField, a: AlgNum, w: AlgNum) -> QuadAn {
    QuadAn {
        a,
        b: field.from_rational(BigRational::zero()),
        w,
    }
}

/// `x + y` (exige mismo `w`).
pub fn q_add(field: &NumberField, x: &QuadAn, y: &QuadAn) -> QuadAn {
    QuadAn {
        a: field.add(&x.a, &y.a),
        b: field.add(&x.b, &y.b),
        w: x.w.clone(),
    }
}

/// `x − y` (exige mismo `w`).
pub fn q_sub(field: &NumberField, x: &QuadAn, y: &QuadAn) -> QuadAn {
    QuadAn {
        a: field.sub(&x.a, &y.a),
        b: field.sub(&x.b, &y.b),
        w: x.w.clone(),
    }
}

/// `−x`.
pub fn q_neg(field: &NumberField, x: &QuadAn) -> QuadAn {
    QuadAn {
        a: field.neg(&x.a),
        b: field.neg(&x.b),
        w: x.w.clone(),
    }
}

/// `x · y` (exige mismo `w`):
/// `(a₁+b₁√w)(a₂+b₂√w) = (a₁a₂ + b₁b₂w) + (a₁b₂ + a₂b₁)√w`.
pub fn q_mul(field: &NumberField, x: &QuadAn, y: &QuadAn) -> QuadAn {
    let aa = field.mul(&x.a, &y.a);
    let bbw = field.mul(&field.mul(&x.b, &y.b), &x.w);
    let a1b2 = field.mul(&x.a, &y.b);
    let a2b1 = field.mul(&y.a, &x.b);
    QuadAn {
        a: field.add(&aa, &bbw),
        b: field.add(&a1b2, &a2b1),
        w: x.w.clone(),
    }
}

/// `x · s` con `s ∈ Q(α)` (escala ambas componentes).
pub fn q_scale_alg(field: &NumberField, x: &QuadAn, s: &AlgNum) -> QuadAn {
    QuadAn {
        a: field.mul(&x.a, s),
        b: field.mul(&x.b, s),
        w: x.w.clone(),
    }
}

/// `x · q` con `q ∈ Q`.
pub fn q_mul_rat(field: &NumberField, x: &QuadAn, q: &BigRational) -> QuadAn {
    QuadAn {
        a: field.mul_rat(&x.a, q),
        b: field.mul_rat(&x.b, q),
        w: x.w.clone(),
    }
}

/// Signo EXACTO de `a + b√w` (con `sign(w) ≥ 0`): caso-análisis sobre
/// `sign(a)`, el signo efectivo de `b√w` y `sign(a² − b²w)`. Total y
/// exacto — sin flotantes.
pub fn q_sign(field: &NumberField, x: &QuadAn) -> i32 {
    let sa = field.sign(&x.a);
    let sb = field.sign(&x.b);
    let sw = field.sign(&x.w); // ≥ 0 por invariante
    // Signo efectivo del término b·√w: 0 si b = 0 o w = 0.
    let sqrt_term = if sw == 0 { 0 } else { sb };
    if sa == 0 && sqrt_term == 0 {
        return 0;
    }
    if sa == 0 {
        return sqrt_term;
    }
    if sqrt_term == 0 {
        return sa;
    }
    if sa == sqrt_term {
        return sa; // mismo signo: la suma lo conserva
    }
    // Signos opuestos: comparar |a| con |b|√w vía a² vs b²w.
    // sign(a + b√w) = sign(a) · sign(a² − b²w).
    let a2 = field.mul(&x.a, &x.a);
    let b2w = field.mul(&field.mul(&x.b, &x.b), &x.w);
    let diff = field.sub(&a2, &b2w);
    sa * field.sign(&diff)
}

// ───────────────────────── tipos públicos (§5.1) ────────────────────────

/// Clase base `K ∈ E_{|K|}(s)` (en producción `E₁₁(5)`): coloring canónico,
/// cuerpo `Q(α)` y distancias² exactas por COLOR (`y[0] = 1` por la
/// deshomogeneización; el color `c` tiene distancia² `y[c]`).
#[derive(Debug, Clone)]
pub struct BaseClass {
    pub index: usize,
    pub sol: usize,
    pub coloring: Coloring,
    pub field: NumberField,
    /// Distancia² del color `c` en `y[c]` (no por perfil); `len = s_used`.
    pub y: Vec<AlgNum>,
    pub class_order: Vec<u8>,
    pub profile: Vec<usize>,
}

/// Opciones del descenso (parametrizadas para los tests §8: `target` chico
/// en los análogos s=3).
#[derive(Debug, Clone)]
pub struct DescentOpts {
    /// Multiplicidad objetivo por clase vieja en el extendido
    /// (producción: 13, perfil `(1,13⁵)`).
    pub target_class_total: usize,
    pub seed: u64,
}

impl Default for DescentOpts {
    fn default() -> Self {
        DescentOpts {
            target_class_total: 13,
            seed: 1,
        }
    }
}

/// Extensión superviviente: socio de diámetro `u`, asignación de las
/// aristas nuevas, discriminante de la torre, `z = |vu|²` y el char-poly
/// del embedding de los `|K|+1` puntos (certificado S–Ö sobre la torre).
#[derive(Debug, Clone)]
pub struct ExtensionSurvivor {
    pub partner: usize,
    /// Colores de las aristas `(v, w)`, `w ∈ K∖{u}` en orden creciente de `w`.
    pub assignment: Vec<u8>,
    pub disc: AlgNum,
    pub z: QuadAn,
    /// `a_1..a_{m}` de `det(λI − M)` (`m = |K|`), sobre la torre.
    pub charpoly12: Vec<QuadAn>,
}

/// Reporte del descenso de una clase base.
#[derive(Debug, Clone)]
pub struct DescentReport {
    pub base_index: usize,
    pub base_sol: usize,
    /// `Σ a_c ≠ |K|−1` o algún `a_c < 0` (chequeo redundante del diseño).
    pub skipped_by_count: bool,
    pub partners_tried: u32,
    pub assignments_enumerated: u64,
    /// Podas por `CM₄` cerrado (profundidad ≥ 3).
    pub pruned_cm4_closed: u64,
    pub z_candidates: u64,
    pub survivors: Vec<ExtensionSurvivor>,
}

// ─────────────────────── clase base real R11 (E₁₁(5)) ──────────────────

/// `BaseClass` REAL de `R11` — el único elemento de `E₁₁(5)` en ventana T2
/// (11-ágono regular convexo). Datos derivados y verificados por el
/// orquestador (ver header y `132/…`):
///
/// - `α = 2cos(2π/11)`, minpoly `p(t) = t⁵ + t⁴ − 4t³ − 3t² + 3t + 1`,
///   raíz mayor aislada en `[1.6, 1.7]` (dyádico `[51/32, 55/32]`;
///   siguiente raíz ≈ 0.83).
/// - Distancias² por paso `s = 1..5` (color `c = s−1`), como polinomios en
///   `α` reducidos mód `p`: `y1 = 2−α`, `y2 = 4−α²`, `y3 = 2+3α−α³`,
///   `y4 = 4α²−α⁴`, `y5 = α⁴+α³−3α²−2α+3` (= `4 sin²(sπ/11)`; diámetro
///   `y5`).
/// - Coloring del 11-ágono: `color(i,j) = min(|i−j|, 11−|i−j|) − 1 ∈
///   {0,…,4}`; cada color aparece 11 veces (perfil `(11,11,11,11,11)`).
/// - `class_order` por `y` decreciente (`y5` diámetro primero):
///   `[4,3,2,1,0]`.
pub fn real_r11_base() -> BaseClass {
    const N: usize = 11;
    // minpoly p(t) = t⁵ + t⁴ − 4t³ − 3t² + 3t + 1 (ascendente).
    let minpoly = IntPoly::from_i64(&[1, 3, -3, -4, 1, 1]);
    // Intervalo aislante [51/32, 55/32] = [1.59375, 1.71875] ⊂ [1.6, 1.7]±,
    // aísla α ≈ 1.68250706 de la siguiente raíz ≈ 0.83.
    let iv = DyInterval::new(Dyadic::from_ratio_pow2(51, 5), Dyadic::from_ratio_pow2(55, 5));
    let field = NumberField::new(minpoly, iv).expect("minpoly R11 squarefree, raíz aislada");

    // Distancias² como AlgNum en α.
    let alpha = field.gen();
    let a2 = field.pow(&alpha, 2);
    let a3 = field.pow(&alpha, 3);
    let a4 = field.pow(&alpha, 4);
    let r = |k: i64| field.from_rational(BigRational::from(BigInt::from(k)));
    // y1 = 2 − α
    let y1 = field.sub(&r(2), &alpha);
    // y2 = 4 − α²
    let y2 = field.sub(&r(4), &a2);
    // y3 = 2 + 3α − α³
    let y3 = field.sub(&field.add(&r(2), &field.mul_rat(&alpha, &BigRational::from(BigInt::from(3)))), &a3);
    // y4 = 4α² − α⁴
    let y4 = field.sub(&field.mul_rat(&a2, &BigRational::from(BigInt::from(4))), &a4);
    // y5 = α⁴ + α³ − 3α² − 2α + 3
    let mut y5 = field.add(&a4, &a3);
    y5 = field.sub(&y5, &field.mul_rat(&a2, &BigRational::from(BigInt::from(3))));
    y5 = field.sub(&y5, &field.mul_rat(&alpha, &BigRational::from(BigInt::from(2))));
    y5 = field.add(&y5, &r(3));
    let y = vec![y1, y2, y3, y4, y5];

    // Coloring del 11-ágono: color(i,j) = min(|i−j|, 11−|i−j|) − 1.
    let mut vec = vec![0u8; num_edges(N)];
    for i in 1..N {
        for j in 0..i {
            let d = i - j;
            let step = d.min(N - d);
            vec[eidx(i, j)] = (step - 1) as u8;
        }
    }
    let coloring = Coloring::from_vec(N, vec);

    // class_order por y decreciente (y5 diámetro primero) ⇒ [4,3,2,1,0].
    let class_order: Vec<u8> = (0..5u8).rev().collect();
    // profile por conteo real de cada color en class_order.
    let mut counts = [0usize; 5];
    for &c in coloring.vec() {
        counts[c as usize] += 1;
    }
    let profile: Vec<usize> = class_order.iter().map(|&c| counts[c as usize]).collect();

    BaseClass {
        index: 11,
        sol: 0,
        coloring,
        field,
        y,
        class_order,
        profile,
    }
}

// ───────────────── clases base reales E₉(4) (ruta n=10) ────────────────
//
// Ruta INCONDICIONAL para n=10 (nota `132/paper/note.tex`, rem:weiverif;
// derivación `132/math/reduction.md` + `n10-collision.md` + `n9-closure.md`):
// un contraejemplo de n=10 tiene perfil rígido `(1,11,11,11,11)` (Lema 1(iii),
// k=5 vía g(4)=9 [E-F 1996]); d=1 ⇒ el borrado de un extremo del diámetro
// deja `K ∈ E₉(4)`, y E₉(4) está **completamente clasificado por E-F 1996**
// (Theorem 1: cuatro clases salvo semejanza — R9, A, B, T). El contraejemplo
// sería una extensión de un punto de una de esas cuatro clases con target de
// multiplicidad 11 por clase vieja (color nuevo = diámetro, mult 1). El
// motor `descend` con `target_class_total = 11` decide la ruta; 0 survivors
// total ⇒ n=10 cerrado apoyado SÓLO en E-F 1996 (Discrete Math. 160 (1996)),
// sin depender de Wei 2012.
//
// a_c := 11 − m_c(K) por color:
//   R9  perfil por color (9,9,9,9)     ⇒ a=(2,2,2,2), Σ=8=|K|−1  → búsqueda real.
//   B   perfil por color (16,9,7,4)    ⇒ a₀=11−16<0             → muerta por conteo.
//   A   perfil por color (15,9,6,6)    ⇒ a₀=11−15<0             → muerta por conteo.
//   T   perfil por color (6,18,6,6)    ⇒ a₁=11−18<0             → muerta por conteo.
// Sólo R9 admite target factible; A,B,T se cierran por conteo (`skipped_by_count`).

/// `BaseClass` REAL de `R9` — nonágono regular, la única clase de `E₉(4)`
/// cuyo perfil por color `(9,9,9,9)` admite el target n=10 `(·,11,11,11,11)`
/// (`a_c = 2 ∀c`). Análogo exacto de [`real_r11_base`] con un paso menos:
///
/// - `α = 2cos(2π/9)`, minpoly `p(t) = t³ − 3t + 1`, raíz mayor `α ≈ 1.53209`
///   aislada en `[48/32, 50/32] = [1.5, 1.5625]` (raíces vecinas ≈ 0.347 y
///   −1.879, ambas fuera).
/// - Distancias² por paso `s = 1..4` (color `c = s−1`), `4 sin²(sπ/9)` como
///   polinomios en `α` reducidos mód `p`: `y1 = 2 − α`, `y2 = 4 − α²`,
///   `y3 = 3`, `y4 = α² + α` (diámetro `y4`). Derivación: con
///   `c_k = 2cos(2kπ/9)`, `c_2 = α²−2`, `c_3 = −1`, `c_4 = α⁴−4α²+2 =
///   −α²−α+2` (usando `α³ = 3α−1`); `4 sin²(sπ/9) = 2 − c_s`.
/// - Coloring del 9-ágono: `color(i,j) = min(|i−j|, 9−|i−j|) − 1 ∈ {0,…,3}`;
///   cada color aparece 9 veces (perfil `(9,9,9,9)`).
pub fn real_r9_base() -> BaseClass {
    const N: usize = 9;
    // minpoly p(t) = t³ − 3t + 1 (ascendente [1, −3, 0, 1]).
    let minpoly = IntPoly::from_i64(&[1, -3, 0, 1]);
    // Intervalo aislante [48/32, 50/32] = [1.5, 1.5625] ⊃ α ≈ 1.5320889.
    let iv = DyInterval::new(Dyadic::from_ratio_pow2(48, 5), Dyadic::from_ratio_pow2(50, 5));
    let field = NumberField::new(minpoly, iv).expect("minpoly R9 squarefree, raíz aislada");

    let alpha = field.gen();
    let a2 = field.pow(&alpha, 2);
    let r = |k: i64| field.from_rational(BigRational::from(BigInt::from(k)));
    // y1 = 2 − α
    let y1 = field.sub(&r(2), &alpha);
    // y2 = 4 − α²
    let y2 = field.sub(&r(4), &a2);
    // y3 = 3
    let y3 = r(3);
    // y4 = α² + α
    let y4 = field.add(&a2, &alpha);
    let y = vec![y1, y2, y3, y4];

    // Coloring del 9-ágono: color(i,j) = min(|i−j|, 9−|i−j|) − 1.
    let mut vec = vec![0u8; num_edges(N)];
    for i in 1..N {
        for j in 0..i {
            let d = i - j;
            let step = d.min(N - d);
            vec[eidx(i, j)] = (step - 1) as u8;
        }
    }
    let coloring = Coloring::from_vec(N, vec);

    let class_order: Vec<u8> = (0..4u8).rev().collect(); // [3,2,1,0], y4 diámetro
    let mut counts = [0usize; 4];
    for &c in coloring.vec() {
        counts[c as usize] += 1;
    }
    let profile: Vec<usize> = class_order.iter().map(|&c| counts[c as usize]).collect();

    BaseClass {
        index: 9,
        sol: 0,
        coloring,
        field,
        y,
        class_order,
        profile,
    }
}

/// Constructor genérico coordinate-based (exacto en `field`): dado el
/// conjunto de puntos `pts = (x,y)` en `Q(α)`, computa las distancias²
/// exactas, las ordena crecientemente → colores `0..s`, y arma el
/// `BaseClass` (color `c` ↔ `y[c]` = `c`-ésima distancia² menor). Usado por
/// la clase no-reticular `T` sobre `Q(√3)`. **Panics** si el número de
/// distancias distintas no es 4 (sanidad E₉(4)).
fn base_from_coords(
    index: usize,
    sol: usize,
    field: NumberField,
    pts: &[(AlgNum, AlgNum)],
) -> BaseClass {
    let n = pts.len();
    let sqd = |i: usize, j: usize| -> AlgNum {
        let dx = field.sub(&pts[i].0, &pts[j].0);
        let dy = field.sub(&pts[i].1, &pts[j].1);
        field.add(&field.mul(&dx, &dx), &field.mul(&dy, &dy))
    };
    // Distancias² distintas.
    let mut dists: Vec<AlgNum> = Vec::new();
    for i in 1..n {
        for j in 0..i {
            let d = sqd(i, j);
            if !dists.iter().any(|e| field.sign(&field.sub(e, &d)) == 0) {
                dists.push(d);
            }
        }
    }
    dists.sort_by(|a, b| field.cmp(a, b));
    let s = dists.len();
    assert_eq!(s, 4, "clase E₉(4) debe tener exactamente 4 distancias, halladas {s}");
    // Coloring: color = índice de la distancia² en `dists`.
    let mut vec = vec![0u8; num_edges(n)];
    for i in 1..n {
        for j in 0..i {
            let d = sqd(i, j);
            let c = dists
                .iter()
                .position(|e| field.sign(&field.sub(e, &d)) == 0)
                .expect("distancia clasificada");
            vec[eidx(i, j)] = c as u8;
        }
    }
    let coloring = Coloring::from_vec(n, vec);
    let mut counts = vec![0usize; s];
    for &c in coloring.vec() {
        counts[c as usize] += 1;
    }
    let class_order: Vec<u8> = (0..s as u8).rev().collect();
    let profile: Vec<usize> = class_order.iter().map(|&c| counts[c as usize]).collect();
    BaseClass {
        index,
        sol,
        coloring,
        field,
        y: dists,
        class_order,
        profile,
    }
}

/// Constructor de una clase RETICULAR de `E₉(4)` (`A`, `B`) sobre `Q`:
/// las distancias² son normas de Loeschian enteras `a²+ab+b²` de las
/// diferencias, así que todo el cuerpo de decisión es `Q` (racional).
/// Color `c` ↔ `c`-ésima distancia² menor. **Panics** si el número de
/// distancias distintas no es 4.
fn lattice_base(index: usize, sol: usize, coords: &[(i64, i64)]) -> BaseClass {
    let field = NumberField::rationals();
    let n = coords.len();
    let norm = |i: usize, j: usize| -> i64 {
        let da = coords[i].0 - coords[j].0;
        let db = coords[i].1 - coords[j].1;
        da * da + da * db + db * db
    };
    let mut dset: Vec<i64> = Vec::new();
    for i in 1..n {
        for j in 0..i {
            let d = norm(i, j);
            if !dset.contains(&d) {
                dset.push(d);
            }
        }
    }
    dset.sort_unstable();
    let s = dset.len();
    assert_eq!(s, 4, "clase reticular E₉(4) debe tener 4 distancias, halladas {s}");
    let mut vec = vec![0u8; num_edges(n)];
    for i in 1..n {
        for j in 0..i {
            let c = dset.iter().position(|&e| e == norm(i, j)).unwrap();
            vec[eidx(i, j)] = c as u8;
        }
    }
    let coloring = Coloring::from_vec(n, vec);
    let y: Vec<AlgNum> = dset
        .iter()
        .map(|&d| field.from_rational(BigRational::from(BigInt::from(d))))
        .collect();
    let mut counts = vec![0usize; s];
    for &c in coloring.vec() {
        counts[c as usize] += 1;
    }
    let class_order: Vec<u8> = (0..s as u8).rev().collect();
    let profile: Vec<usize> = class_order.iter().map(|&c| counts[c as usize]).collect();
    BaseClass {
        index,
        sol,
        coloring,
        field,
        y,
        class_order,
        profile,
    }
}

/// Clase reticular `B` de `E₉(4)` (Fig. 1 arriba-izquierda de E-F 1996):
/// R₆⁺ + 2 puntas adyacentes; distancias² `{1,3,4,7}`, perfil por distancia
/// decreciente `(4,7,9,16)` ⇒ por color `(16,9,7,4)`. Coordenadas reticulares
/// de `132/literature/nine_point_four_distance.json`.
pub fn real_b_base() -> BaseClass {
    let coords = [
        (0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1), (1, 1), (2, -1),
    ];
    lattice_base(9, 1, &coords)
}

/// Clase reticular `A` de `E₉(4)` (Fig. 1 medio de E-F 1996): pieza de `L△`
/// de filas 2/3/3/1; distancias² `{1,3,4,7}`, perfil por distancia decreciente
/// `(6,6,9,15)` ⇒ por color `(15,9,6,6)`.
pub fn real_a_base() -> BaseClass {
    let coords = [
        (0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1),
    ];
    lattice_base(9, 2, &coords)
}

/// Clase NO reticular `T` de `E₉(4)` (Fig. 1 arriba-derecha de E-F 1996):
/// tres triángulos equiláteros concéntricos, sobre `Q(√3)`. Distancias²
/// `{3, 6+3√3, 12+6√3, 21+12√3}`, perfil por distancia decreciente
/// `(6,6,18,6)` ⇒ por color `(6,18,6,6)`. Coordenadas exactas en `Q(√3)`
/// de `132/literature/nine_point_four_distance.json` (derivación en
/// `132/math/n9-closure.md` §3: radios `t=1`, `s=1+√3`, `R=2+√3`).
pub fn real_t_base() -> BaseClass {
    // minpoly de √3: t² − 3 (ascendente [−3, 0, 1]); raíz +√3 ≈ 1.732 aislada
    // en [3/2, 2] (la otra raíz es −√3).
    let minpoly = IntPoly::from_i64(&[-3, 0, 1]);
    let iv = DyInterval::new(Dyadic::from_ratio_pow2(3, 1), Dyadic::from_ratio_pow2(4, 1));
    let field = NumberField::new(minpoly, iv).expect("minpoly √3 squarefree, raíz aislada");
    let b = field.gen();
    // mk(rn,rd,cn,cd) = rn/rd + (cn/cd)·√3.
    let mk = |rn: i64, rd: i64, cn: i64, cd: i64| -> AlgNum {
        let r = field.from_rational(BigRational::new(BigInt::from(rn), BigInt::from(rd)));
        let c = field.mul_rat(&b, &BigRational::new(BigInt::from(cn), BigInt::from(cd)));
        field.add(&r, &c)
    };
    // interno (abajo, circunradio 1); intermedio (abajo, 1+√3); grande (arriba, 2+√3).
    let pts: Vec<(AlgNum, AlgNum)> = vec![
        (mk(0, 1, 0, 1), mk(-1, 1, 0, 1)),   // interno P0 (0, −1)
        (mk(0, 1, 1, 2), mk(1, 2, 0, 1)),    // interno P1 (√3/2, 1/2)
        (mk(0, 1, -1, 2), mk(1, 2, 0, 1)),   // interno P2 (−√3/2, 1/2)
        (mk(0, 1, 0, 1), mk(-1, 1, -1, 1)),  // interm P3 (0, −1−√3)
        (mk(3, 2, 1, 2), mk(1, 2, 1, 2)),    // interm P4 ((3+√3)/2, (1+√3)/2)
        (mk(-3, 2, -1, 2), mk(1, 2, 1, 2)),  // interm P5 (−(3+√3)/2, (1+√3)/2)
        (mk(0, 1, 0, 1), mk(2, 1, 1, 1)),    // grande P6 (0, 2+√3)
        (mk(3, 2, 1, 1), mk(-1, 1, -1, 2)),  // grande P7 ((3+2√3)/2, −(2+√3)/2)
        (mk(-3, 2, -1, 1), mk(-1, 1, -1, 2)),// grande P8 (−(3+2√3)/2, −(2+√3)/2)
    ];
    base_from_coords(9, 3, field, &pts)
}

/// Las cuatro clases de `E₉(4)` (E-F 1996 Theorem 1) para la ruta n=10,
/// en orden `[R9, B, A, T]`.
pub fn n10_bases() -> Vec<BaseClass> {
    vec![real_r9_base(), real_b_base(), real_a_base(), real_t_base()]
}

// ───────────────────────── helpers internos ────────────────────────────

/// Evalúa un `cm::Poly` (multivariado disperso homogéneo) en el punto
/// `y` sobre `Q(α)` → `AlgNum`. Espejo exacto de la evaluación de
/// `leafcert::solve` pero sobre el cuerpo (sin flotantes).
fn eval_poly_algnum(field: &NumberField, p: &crate::cm::Poly, y: &[AlgNum]) -> AlgNum {
    let mut acc = field.from_rational(BigRational::zero());
    for term in &p.terms {
        let mut m = field.from_rational(BigRational::from(BigInt::from(term.coef)));
        for (v, &e) in term.exps.iter().enumerate() {
            if e > 0 {
                let p_ve = field.pow(&y[v], e as u64);
                m = field.mul(&m, &p_ve);
            }
        }
        acc = field.add(&acc, &m);
    }
    acc
}

/// Coeficiente `[z^zdeg]` de `cm4({...})` visto como polinomio en la
/// variable de color `zvar`: suma de los términos con `exps[zvar] == zdeg`,
/// evaluados en `y` sobre las variables restantes (la componente `zvar` se
/// omite). Devuelve `AlgNum` (el coeficiente `A`, `B` o `C` de `Az²+Bz+C`).
fn eval_z_coeff(
    field: &NumberField,
    p: &crate::cm::Poly,
    zvar: usize,
    zdeg: u8,
    y: &[AlgNum],
) -> AlgNum {
    let mut acc = field.from_rational(BigRational::zero());
    for term in &p.terms {
        if term.exps[zvar] != zdeg {
            continue;
        }
        let mut m = field.from_rational(BigRational::from(BigInt::from(term.coef)));
        for (v, &e) in term.exps.iter().enumerate() {
            if v == zvar || e == 0 {
                continue;
            }
            let p_ve = field.pow(&y[v], e as u64);
            m = field.mul(&m, &p_ve);
        }
        acc = field.add(&acc, &m);
    }
    acc
}

/// Construye el coloring extendido `n = base+1` con: prefijo = coloring de
/// `K`; aristas `(v, w)` (`v = |K|`) con color `assigned[w]` si
/// `Some`, `0` si `None`; arista `(v, u)` con el color nuevo `s_used`.
fn build_extended(
    base: &Coloring,
    u: usize,
    assigned: &[Option<u8>],
    s_used: usize,
) -> Coloring {
    let nb = base.n();
    let v = nb; // vértice nuevo
    let n = nb + 1;
    let mut vec = vec![0u8; num_edges(n)];
    // Prefijo = coloring de K (mismo orden de vectorización).
    vec[..num_edges(nb)].copy_from_slice(base.vec());
    // Aristas (v, w), w < v = nb.
    for (w, item) in assigned.iter().enumerate() {
        vec[eidx(v, w)] = item.unwrap_or(0);
    }
    // Arista (v, u): color nuevo s_used.
    vec[eidx(v, u)] = s_used as u8;
    Coloring::from_vec(n, vec)
}

/// Coeficientes `(A, B, C)` de `CM₄({v,u,a,b}) = A z² + B z + C` en la
/// variable de color nueva `s_used` (= `z`), evaluados en `base.y`.
fn z_quadratic(
    base: &BaseClass,
    field: &NumberField,
    ext: &Coloring,
    u: usize,
    a: usize,
    b: usize,
    s_used: usize,
) -> (AlgNum, AlgNum, AlgNum) {
    let v = base.coloring.n();
    let poly = cm4(ext, [v, u, a, b]);
    let ca = eval_z_coeff(field, &poly, s_used, 2, &base.y);
    let cb = eval_z_coeff(field, &poly, s_used, 1, &base.y);
    let cc = eval_z_coeff(field, &poly, s_used, 0, &base.y);
    (ca, cb, cc)
}

/// Matriz `M` `nb×nb` de S–Ö Thm 11 del extendido (referencia = vértice
/// nuevo `v = nb`), sobre la torre `Q(α)(√w)` con `w = z.w`. `G(i,v) = z`
/// si `i == u` (nuevo diámetro), si no `y[assigned[i]]`; `G(i,j) = y[color]`.
fn build_m_tower(
    base: &BaseClass,
    field: &NumberField,
    u: usize,
    assigned: &[Option<u8>],
    z: &QuadAn,
) -> Vec<Vec<QuadAn>> {
    let nb = base.coloring.n();
    let w = z.w.clone();
    let zero = field.from_rational(BigRational::zero());
    let gv = |i: usize| -> QuadAn {
        if i == u {
            z.clone()
        } else {
            let c = assigned[i].expect("arista nueva asignada") as usize;
            q_lift(field, base.y[c].clone(), w.clone())
        }
    };
    let gij = |i: usize, j: usize| -> QuadAn {
        if i == j {
            q_lift(field, zero.clone(), w.clone())
        } else {
            let c = base.coloring.color(i, j) as usize;
            q_lift(field, base.y[c].clone(), w.clone())
        }
    };
    let mut m = vec![vec![q_lift(field, zero.clone(), w.clone()); nb]; nb];
    for (i, row) in m.iter_mut().enumerate() {
        let gvi = gv(i);
        for (j, cell) in row.iter_mut().enumerate() {
            let gvj = gv(j);
            let sum = q_add(field, &gvi, &gvj);
            *cell = q_sub(field, &sum, &gij(i, j));
        }
    }
    m
}

/// Procesa una asignación completa (contrato §5.2-3,4): resuelve `z`
/// cuadrático, intersecta entre cuádruplas y aplica el veredicto final
/// (nuevo diámetro estricto + char-poly PSD ∧ rango ≤ 2 en la torre).
#[allow(clippy::too_many_arguments)]
fn process_assignment(
    base: &BaseClass,
    field: &NumberField,
    u: usize,
    s_used: usize,
    _target: usize,
    assigned: &[Option<u8>],
    report: &mut DescentReport,
) {
    let nb = base.coloring.n();
    let ext = build_extended(&base.coloring, u, assigned, s_used);
    let others: Vec<usize> = (0..nb).filter(|&w| w != u).collect();
    // Cuádruplas {v,u,a,b}: coeficientes (A,B,C) de A z² + B z + C.
    let mut quads: Vec<(AlgNum, AlgNum, AlgNum)> = Vec::new();
    for i in 0..others.len() {
        for j in (i + 1)..others.len() {
            quads.push(z_quadratic(base, field, &ext, u, others[i], others[j], s_used));
        }
    }
    // Primera cuádrupla con A ≠ 0 o B ≠ 0.
    let pivot = quads
        .iter()
        .position(|(ca, cb, _)| field.sign(ca) != 0 || field.sign(cb) != 0);
    let pivot = match pivot {
        Some(p) => p,
        None => {
            // Todas degeneradas en z. Si alguna C ≠ 0 ⇒ inconsistente.
            if quads.iter().any(|(_, _, cc)| field.sign(cc) != 0) {
                return;
            }
            // Underdetermined (no esperado): survivor con flag (z degenerado).
            let w = field.from_rational(BigRational::one());
            let zz = q_lift(field, field.from_rational(BigRational::zero()), w.clone());
            report.z_candidates += 1;
            report.survivors.push(ExtensionSurvivor {
                partner: u,
                assignment: others.iter().map(|&w| assigned[w].unwrap()).collect(),
                disc: field.from_rational(BigRational::zero()),
                z: zz,
                charpoly12: Vec::new(),
            });
            return;
        }
    };
    let (pa, pb, pc) = quads[pivot].clone();
    let candidates = solve_z_candidates(field, &pa, &pb, &pc);
    for z in &candidates {
        // Intersección: A_i z² + B_i z + C_i = 0 en TODAS las cuádruplas.
        let w = z.w.clone();
        let z2 = q_mul(field, z, z);
        let consistent = quads.iter().all(|(ca, cb, cc)| {
            let ta = q_lift(field, ca.clone(), w.clone());
            let tb = q_lift(field, cb.clone(), w.clone());
            let tc = q_lift(field, cc.clone(), w.clone());
            let mut val = q_mul(field, &ta, &z2);
            val = q_add(field, &val, &q_mul(field, &tb, z));
            val = q_add(field, &val, &tc);
            q_sign(field, &val) == 0
        });
        if !consistent {
            continue;
        }
        report.z_candidates += 1;
        // Nuevo diámetro estricto: z > y_c ∀ c.
        let strict = (0..s_used).all(|c| {
            let yc = q_lift(field, base.y[c].clone(), w.clone());
            q_sign(field, &q_sub(field, z, &yc)) > 0
        });
        if !strict {
            continue;
        }
        // Certificado char-poly S–Ö sobre la torre.
        let m = build_m_tower(base, field, u, assigned, z);
        let cp = charpoly_flv_tower(field, &m);
        if !psd_rank_le_2(field, &cp) {
            continue;
        }
        let dim = m.len();
        report.survivors.push(ExtensionSurvivor {
            partner: u,
            assignment: others.iter().map(|&w| assigned[w].unwrap()).collect(),
            disc: z.w.clone(),
            z: z.clone(),
            charpoly12: cp[1..=dim].to_vec(),
        });
    }
}

/// Raíces `z ∈ Q(α)(√disc)` de `A z² + B z + C = 0` (`disc = B² − 4AC`),
/// con `A ≠ 0` o `B ≠ 0` garantizado. `disc < 0` ⇒ sin raíces reales.
fn solve_z_candidates(field: &NumberField, ca: &AlgNum, cb: &AlgNum, cc: &AlgNum) -> Vec<QuadAn> {
    let sa = field.sign(ca);
    if sa == 0 {
        // Lineal B z + C = 0 ⇒ z = −C/B (B ≠ 0). Torre trivial (b = 0).
        let inv_b = field.inv(cb).expect("B ≠ 0");
        let za = field.neg(&field.mul(cc, &inv_b));
        let w = field.from_rational(BigRational::one());
        return vec![q_lift(field, za, w)];
    }
    // Cuadrática: disc = B² − 4AC.
    let b2 = field.mul(cb, cb);
    let four_ac = field.mul_rat(&field.mul(ca, cc), &BigRational::from(BigInt::from(4)));
    let disc = field.sub(&b2, &four_ac);
    let sd = field.sign(&disc);
    if sd < 0 {
        return Vec::new();
    }
    // z = (−B ± √disc) / (2A) = (−B/2A) ± (1/2A)·√disc.
    let inv_2a = field
        .inv(&field.mul_rat(ca, &BigRational::from(BigInt::from(2))))
        .expect("A ≠ 0");
    let base_a = field.neg(&field.mul(cb, &inv_2a));
    if sd == 0 {
        return vec![QuadAn {
            a: base_a,
            b: field.from_rational(BigRational::zero()),
            w: disc,
        }];
    }
    let plus = QuadAn {
        a: base_a.clone(),
        b: inv_2a.clone(),
        w: disc.clone(),
    };
    let minus = QuadAn {
        a: base_a,
        b: field.neg(&inv_2a),
        w: disc,
    };
    vec![plus, minus]
}

/// PSD ∧ rango ≤ 2 desde el char-poly `[a_0..a_m]` de una matriz simétrica
/// (autovalores reales): `PSD ⟺ sign(a_j) ∈ {0, (−1)^{m−j}}`;
/// `rango ≤ 2 ⟺ a_j = 0 ∀ j < m − 2` (contrato §4.1-6 sobre la torre).
fn psd_rank_le_2(field: &NumberField, cp: &[QuadAn]) -> bool {
    let m = cp.len() - 1; // grado
    for (j, coef) in cp.iter().enumerate() {
        let s = q_sign(field, coef);
        // PSD: signo alternante permitido {0, (−1)^{m−j}}.
        let parity = if (m - j).is_multiple_of(2) { 1 } else { -1 };
        if s != 0 && s != parity {
            return false;
        }
        // rango ≤ 2: coeficientes por debajo de m−2 deben anularse.
        if j + 2 < m && s != 0 {
            return false;
        }
    }
    true
}

/// Char-poly por Faddeev–LeVerrier sobre la torre `Q(α)(√w)`: matriz `M`
/// `m×m` de `QuadAn`, devuelve `[a_0, …, a_m]` ascendente con `a_m = 1`.
fn charpoly_flv_tower(field: &NumberField, mat: &[Vec<QuadAn>]) -> Vec<QuadAn> {
    let dim = mat.len();
    let w = mat[0][0].w.clone();
    let zero = q_lift(field, field.from_rational(BigRational::zero()), w.clone());
    let one = q_lift(field, field.from_rational(BigRational::one()), w.clone());
    let mut a = vec![zero.clone(); dim + 1];
    a[dim] = one.clone();
    if dim == 0 {
        return a;
    }
    // M = M₁ = I.
    let mut mmat: Vec<Vec<QuadAn>> = (0..dim)
        .map(|i| {
            (0..dim)
                .map(|j| if i == j { one.clone() } else { zero.clone() })
                .collect()
        })
        .collect();
    let matmul = |x: &[Vec<QuadAn>], y: &[Vec<QuadAn>]| -> Vec<Vec<QuadAn>> {
        let mut r = vec![vec![zero.clone(); dim]; dim];
        for i in 0..dim {
            for j in 0..dim {
                let mut acc = zero.clone();
                for (k, yrow) in y.iter().enumerate() {
                    acc = q_add(field, &acc, &q_mul(field, &x[i][k], &yrow[j]));
                }
                r[i][j] = acc;
            }
        }
        r
    };
    for k in 1..=dim {
        let am = matmul(mat, &mmat);
        // traza.
        let mut t = zero.clone();
        for (i, row) in am.iter().enumerate() {
            t = q_add(field, &t, &row[i]);
        }
        // a_{dim−k} = −(1/k)·tr(AM).
        let inv_k = BigRational::new(BigInt::from(-1), BigInt::from(k as i64));
        a[dim - k] = q_mul_rat(field, &t, &inv_k);
        if k < dim {
            let coef = a[dim - k].clone();
            mmat = am;
            for (i, row) in mmat.iter_mut().enumerate() {
                row[i] = q_add(field, &row[i], &coef);
            }
        }
    }
    a
}

// ───────────────────────── API pública (§5.2) ──────────────────────────

/// Descenso n=12 ∧ k=6 de una clase base (contrato §5.2, diseño §2.7).
pub fn descend(base: &BaseClass, opts: &DescentOpts) -> DescentReport {
    let g = &base.coloring;
    let nb = g.n(); // |K|
    let s_used = base.y.len();
    let field = &base.field;
    let target = opts.target_class_total;

    let mut report = DescentReport {
        base_index: base.index,
        base_sol: base.sol,
        skipped_by_count: false,
        partners_tried: 0,
        assignments_enumerated: 0,
        pruned_cm4_closed: 0,
        z_candidates: 0,
        survivors: Vec::new(),
    };

    // 1. a_c := target − m_c por COLOR (contrato §5.2-1).
    let mut counts = vec![0usize; s_used];
    for &c in g.vec() {
        counts[c as usize] += 1;
    }
    let mut a_c = Vec::with_capacity(s_used);
    let mut sum_a: i64 = 0;
    let mut negative = false;
    for c in counts.iter() {
        let ac = target as i64 - *c as i64;
        if ac < 0 {
            negative = true;
        }
        sum_a += ac;
        a_c.push(ac);
    }
    if negative || sum_a != nb as i64 - 1 {
        report.skipped_by_count = true;
        return report;
    }
    let a_c: Vec<usize> = a_c.into_iter().map(|x| x as usize).collect();

    // 2. Enumeración: socio u × asignación (backtracking con poda CM₄ cerrada).
    for u in 0..nb {
        report.partners_tried += 1;
        // Aristas nuevas: (v, w) para w ∈ 0..nb, w ≠ u, en orden creciente.
        let ws: Vec<usize> = (0..nb).filter(|&w| w != u).collect();
        let mut assigned: Vec<Option<u8>> = vec![None; nb];
        let mut remaining = a_c.clone();
        backtrack_assign(
            base, field, u, &ws, s_used, target, 0, &mut assigned, &mut remaining,
            &mut report,
        );
    }
    report
}

/// Backtracking DFS sobre la asignación de las aristas nuevas `(v, ws[k])`
/// a colores viejos con multiplicidades exactamente `remaining`. Poda desde
/// profundidad 3: cada 4-subconjunto `{v, ws[k], a, b}` con `a, b` ya
/// asignados da `CM₄ = 0` cerrado en `Q(α)` ⇒ `≠ 0` poda (contrato §5.2-2).
#[allow(clippy::too_many_arguments)]
fn backtrack_assign(
    base: &BaseClass,
    field: &NumberField,
    u: usize,
    ws: &[usize],
    s_used: usize,
    target: usize,
    depth: usize,
    assigned: &mut [Option<u8>],
    remaining: &mut [usize],
    report: &mut DescentReport,
) {
    if depth == ws.len() {
        report.assignments_enumerated += 1;
        process_assignment(base, field, u, s_used, target, assigned, report);
        return;
    }
    let w = ws[depth];
    for c in 0..s_used {
        if remaining[c] == 0 {
            continue;
        }
        remaining[c] -= 1;
        assigned[w] = Some(c as u8);
        // Poda CM₄ cerrada: quadruplas {v, w, a, b} con a,b ya asignados.
        let mut pruned = false;
        let prev: Vec<usize> = ws[..depth].to_vec();
        'outer: for i in 0..prev.len() {
            for j in (i + 1)..prev.len() {
                let a = prev[i];
                let b = prev[j];
                let v = base.coloring.n();
                let ext = build_extended(&base.coloring, u, assigned, s_used);
                let poly = cm4(&ext, [v, w, a, b]);
                let val = eval_poly_algnum(field, &poly, &base.y);
                if field.sign(&val) != 0 {
                    report.pruned_cm4_closed += 1;
                    pruned = true;
                    break 'outer;
                }
            }
        }
        if !pruned {
            backtrack_assign(
                base, field, u, ws, s_used, target, depth + 1, assigned, remaining, report,
            );
        }
        assigned[w] = None;
        remaining[c] += 1;
    }
}

/// Serialización JSON de una línea del reporte (estilo `run.rs`, sin serde).
pub fn descent_to_json(r: &DescentReport) -> String {
    let survivors: Vec<String> = r
        .survivors
        .iter()
        .map(|s| {
            let asg: Vec<String> = s.assignment.iter().map(|c| c.to_string()).collect();
            format!(
                "{{\"partner\":{},\"assignment\":[{}],\"charpoly_len\":{}}}",
                s.partner,
                asg.join(","),
                s.charpoly12.len()
            )
        })
        .collect();
    format!(
        "{{\"format\":\"FEWDE12A\",\"base_index\":{},\"base_sol\":{},\
\"skipped_by_count\":{},\"partners_tried\":{},\"assignments_enumerated\":{},\
\"pruned_cm4_closed\":{},\"z_candidates\":{},\"survivors_count\":{},\
\"survivors\":[{}]}}",
        r.base_index,
        r.base_sol,
        r.skipped_by_count,
        r.partners_tried,
        r.assignments_enumerated,
        r.pruned_cm4_closed,
        r.z_candidates,
        r.survivors.len(),
        survivors.join(",")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Estructura EXACTA de R11 (sin flotantes): 11 vértices, 5 colores con
    /// multiplicidad 11 cada uno, `class_order` por `y` decreciente y `y5`
    /// diámetro estricto sobre `Q(α)`.
    #[test]
    fn real_r11_structure_exact() {
        let base = real_r11_base();
        assert_eq!(base.coloring.n(), 11);
        assert_eq!(base.y.len(), 5);
        // Cada color aparece exactamente 11 veces (55 = 5·11 pares).
        let mut counts = [0usize; 5];
        for &c in base.coloring.vec() {
            counts[c as usize] += 1;
        }
        assert_eq!(counts, [11, 11, 11, 11, 11]);
        assert_eq!(base.profile, vec![11, 11, 11, 11, 11]);
        assert_eq!(base.class_order, vec![4, 3, 2, 1, 0]);
        // y estrictamente creciente en el paso ⇒ y5 (color 4) es el diámetro.
        let f = &base.field;
        for c in 0..4 {
            let diff = f.sub(&base.y[c + 1], &base.y[c]);
            assert_eq!(f.sign(&diff), 1, "y{} debe superar a y{}", c + 2, c + 1);
        }
        // Todas las distancias² son positivas.
        for (c, y) in base.y.iter().enumerate() {
            assert_eq!(f.sign(y), 1, "y{} debe ser > 0", c + 1);
        }
    }

    /// Regresión del descenso real: R11 con target de perfil `(1,13⁵)`
    /// (`target_class_total = 13`) produce **0 survivors** ⇒ la rama
    /// n=12 ∧ k=6 está CERRADA. Corrida completa, exacta en `Q(α)` / la
    /// torre `Q(α)(√disc)`; sin flotantes en la ruta de decisión.
    #[test]
    fn real_r11_descent_closes_n12_k6() {
        let base = real_r11_base();
        let opts = DescentOpts {
            target_class_total: 13,
            seed: 1,
        };
        let report = descend(&base, &opts);
        assert!(!report.skipped_by_count, "R11 no debe saltarse por conteo");
        assert_eq!(report.partners_tried, 11);
        // VEREDICTO documentado: 0 survivors ⇒ n=12 ∧ k=6 cerrado.
        assert_eq!(
            report.survivors.len(),
            0,
            "esperado 0 survivors (rama cerrada); hallados: {:?}",
            report
                .survivors
                .iter()
                .map(|s| (s.partner, s.assignment.clone()))
                .collect::<Vec<_>>()
        );
    }

    // ─────────────────── ruta n=10 (E₉(4), sin Wei 2012) ────────────────

    /// Estructura EXACTA de R9 (sin flotantes): 9 vértices, 4 colores con
    /// multiplicidad 9 cada uno, `y` estrictamente creciente en el paso ⇒
    /// `y4` (color 3) es el diámetro; todas las distancias² > 0.
    #[test]
    fn real_r9_structure_exact() {
        let base = real_r9_base();
        assert_eq!(base.coloring.n(), 9);
        assert_eq!(base.y.len(), 4);
        let mut counts = [0usize; 4];
        for &c in base.coloring.vec() {
            counts[c as usize] += 1;
        }
        assert_eq!(counts, [9, 9, 9, 9]);
        assert_eq!(base.profile, vec![9, 9, 9, 9]);
        assert_eq!(base.class_order, vec![3, 2, 1, 0]);
        let f = &base.field;
        for c in 0..3 {
            let diff = f.sub(&base.y[c + 1], &base.y[c]);
            assert_eq!(f.sign(&diff), 1, "y{} debe superar a y{}", c + 2, c + 1);
        }
        for (c, y) in base.y.iter().enumerate() {
            assert_eq!(f.sign(y), 1, "y{} debe ser > 0", c + 1);
        }
        // y3 = 3 exacto.
        let three = f.from_rational(BigRational::from(BigInt::from(3)));
        assert_eq!(f.sign(&f.sub(&base.y[2], &three)), 0, "y3 = 3");
    }

    /// Perfiles por color EXACTOS de las tres clases restantes de E₉(4)
    /// (sin flotantes): B=(16,9,7,4), A=(15,9,6,6), T=(6,18,6,6). Estas
    /// clases mueren por conteo frente al target n=10 (algún m_c > 11).
    #[test]
    fn real_e9_other_classes_profiles_exact() {
        let count_by_color = |base: &BaseClass| -> Vec<usize> {
            let mut counts = vec![0usize; base.y.len()];
            for &c in base.coloring.vec() {
                counts[c as usize] += 1;
            }
            counts
        };
        assert_eq!(real_b_base().coloring.n(), 9);
        assert_eq!(count_by_color(&real_b_base()), vec![16, 9, 7, 4]);
        assert_eq!(count_by_color(&real_a_base()), vec![15, 9, 6, 6]);
        assert_eq!(count_by_color(&real_t_base()), vec![6, 18, 6, 6]);
        // T sobre Q(√3): grado 2 y y1 = 3 exacto.
        let t = real_t_base();
        assert_eq!(t.field.degree(), 2);
        let three = t.field.from_rational(BigRational::from(BigInt::from(3)));
        assert_eq!(t.field.sign(&t.field.sub(&t.y[0], &three)), 0, "T y1 = 3");
    }

    /// **Regresión de la ruta n=10 incondicional (E-F 1996, sin Wei 2012).**
    /// Perfil de fallo forzado `(1,11,11,11,11)` ⇒ `target_class_total = 11`.
    /// - R9: `a_c = 2 ∀c`, corrida completa exacta ⇒ **0 survivors**.
    /// - B, A, T: `skipped_by_count` (algún `a_c < 0`) ⇒ 0 survivors por conteo.
    ///
    /// Total 0 ⇒ n=10 CERRADO apoyado sólo en la clasificación E₉(4) de
    /// Erdős–Fishburn 1996.
    #[test]
    fn real_e9_descent_closes_n10() {
        let opts = DescentOpts {
            target_class_total: 11,
            seed: 1,
        };
        // R9: búsqueda real, 0 survivors.
        let r9 = descend(&real_r9_base(), &opts);
        assert!(!r9.skipped_by_count, "R9 no debe saltarse por conteo");
        assert_eq!(r9.partners_tried, 9);
        assert_eq!(
            r9.survivors.len(),
            0,
            "R9 esperado 0 survivors (n=10 cerrado); hallados: {:?}",
            r9.survivors
                .iter()
                .map(|s| (s.partner, s.assignment.clone()))
                .collect::<Vec<_>>()
        );
        // B, A, T: muertas por conteo.
        for (name, base) in [
            ("B", real_b_base()),
            ("A", real_a_base()),
            ("T", real_t_base()),
        ] {
            let rep = descend(&base, &opts);
            assert!(rep.skipped_by_count, "clase {name} debe morir por conteo");
            assert_eq!(rep.survivors.len(), 0, "clase {name}: 0 survivors");
        }
    }
}
