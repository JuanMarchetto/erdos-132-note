//! Certificado de embedding SIN coordenadas (diseño `phase-c-design.md`
//! §2.6 item 3; contrato paso 3 §4). Dada una hoja con distancias²
//! EXACTAS `y = y(α)` sobre un cuerpo `K = Q(α)` ([`crate::algnum`]),
//! decide realizabilidad en `R^d` construyendo la matriz `C` de
//! Szöllősi–Östergård (Teorema 11 = 4.1 del primario
//! `literature/sources/szollosi.txt`, líneas 542–555) y su polinomio
//! característico EXACTO por Faddeev–LeVerrier sobre `K`.
//!
//! **Teorema 11 (S–Ö).** Existen `n` vectores distintos `v₁,…,vₙ ∈ R^d`
//! con distancias mutuas `µ(vᵢ,vⱼ)` sii la matriz `(n−1)×(n−1)`
//!
//! ```text
//!   C := [ µ(vᵢ,vₙ)² + µ(vⱼ,vₙ)² − µ(vᵢ,vⱼ)² ]_{i,j=1}^{n−1}
//! ```
//!
//! es PSD, `rank C ⩽ d`, `Cᵢᵢ > 0 ∀i` y `Cᵢⱼ < (Cᵢᵢ+Cⱼⱼ)/2 ∀ i<j`.
//! (Es un Gram: `Cᵢⱼ = 2⟨vᵢ−vₙ, vⱼ−vₙ⟩` por la identidad de
//! polarización — NO lleva el `+δᵢⱼ` de la variante esférica; se sigue
//! el enunciado literal de Thm 11.)
//!
//! Como `C` es simétrica sus autovalores son reales, de modo que del
//! polinomio característico `p(λ)=det(λI−C)=Σ aₖλᵏ` (con `a_m=1`,
//! `m=n−1`) salen los tres veredictos con UN solo cómputo exacto
//! (diseño §2.6-(3)):
//!
//! - **PSD** ⟺ los coeficientes ALTERNAN en signo, i.e. `sign(a_j) ∈
//!   {0, (−1)^{m−j}}` (todos los autovalores `⩾ 0` ⟺ todas las simétricas
//!   elementales `eₖ ⩾ 0`, y `a_{m−k}=(−1)^k eₖ`).
//! - **rank ⩽ d** ⟺ `eₖ = 0 ∀ k > d` ⟺ `a_j = 0 ∀ j < m − d` (sólo los
//!   `d+1` coeficientes de cabeza pueden ser no nulos).
//! - **puntos distintos** ⟺ `Cᵢᵢ > 0` y `Cᵢᵢ + Cⱼⱼ − 2Cᵢⱼ > 0` (mismo
//!   Thm 11; desigualdades exactas sobre entradas de `C`).
//!
//! Realizable ⟺ pasa los tres. El char-poly ES el certificado
//! (re-chequeable: signos exactos vía [`crate::algnum::NumberField::sign`]).
//!
//! Sin flotantes en ningún camino de decisión: toda la aritmética es
//! exacta sobre `Q(α)` (BigRational/IntPoly/Sturm).

#![allow(dead_code)]

use crate::algnum::{AlgNum, NumberField};
use crate::colorgraph::Coloring;
use crate::leafcert::verify::VerifiedSolution;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

// ─────────────────────────── tipo público ─────────────────────────────

/// Certificado de embedding de una hoja: la matriz `C` de S–Ö Thm 11 se
/// resume EXACTAMENTE en su polinomio característico sobre `Q(α)`, del
/// que se leen PSD, rango y distinción de puntos.
#[derive(Debug, Clone)]
pub struct EmbeddingCert {
    /// Orden `m = n − 1` de la matriz `C` (con `n` = puntos de la hoja).
    pub dim: usize,
    /// Rango objetivo `d` (dimensión ambiente; `d = 2` para el plano).
    pub target_rank: usize,
    /// Coeficientes de `p(λ)=det(λI−C)`, ASCENDENTES: `charpoly[k]` es el
    /// coeficiente de `λᵏ`; `len == dim+1` y `charpoly[dim] == 1`.
    pub charpoly: Vec<AlgNum>,
    /// Signo exacto (`−1/0/+1`) de cada `charpoly[k]` en `α`.
    pub charpoly_signs: Vec<i32>,
    /// `C` es PSD (los signos de `charpoly` alternan, con ceros).
    pub psd: bool,
    /// `rank C ⩽ target_rank` (`charpoly[j]=0 ∀ j < dim − target_rank`).
    pub rank_le: bool,
    /// Distinción de puntos: `Cᵢᵢ>0 ∀i` y `Cᵢᵢ+Cⱼⱼ−2Cᵢⱼ>0 ∀ i<j`.
    pub points_distinct: bool,
    /// Realizable ⟺ `psd ∧ rank_le ∧ points_distinct`.
    pub realizable: bool,
}

// ───────────────────────────── API pública ────────────────────────────

/// Construye la matriz `C` `(n−1)×(n−1)` de S–Ö Thm 11 para la hoja `g`
/// con distancias² exactas `y` (con `y[color(i,j)]` = `µ(vᵢ,vⱼ)²` en
/// `Q(α)`) sobre `field`, y devuelve su certificado de embedding para
/// `R^{target_rank}`. `y` se indexa por color (mismo convenio que
/// [`VerifiedSolution::y`]); su escala global es irrelevante (escalar `C`
/// por una constante positiva preserva PSD/rango/distinción).
pub fn certify_embedding(
    field: &NumberField,
    g: &Coloring,
    y: &[AlgNum],
    target_rank: usize,
) -> EmbeddingCert {
    let c = build_c_matrix(field, g, y);
    let m = c.len();
    let charpoly = charpoly_faddeev_leverrier(field, &c);
    let charpoly_signs: Vec<i32> = charpoly.iter().map(|a| field.sign(a)).collect();

    // PSD ⟺ sign(a_j) ∈ {0, (−1)^{m−j}} para todo j (alternancia con ceros).
    let mut psd = true;
    for (j, &s) in charpoly_signs.iter().enumerate() {
        let want = if (m - j).is_multiple_of(2) { 1 } else { -1 };
        if s != 0 && s != want {
            psd = false;
            break;
        }
    }

    // rank ⩽ target_rank ⟺ a_j = 0 para todo j < m − target_rank.
    let cutoff = m.saturating_sub(target_rank);
    let rank_le = charpoly_signs.iter().take(cutoff).all(|&s| s == 0);

    // Distinción: Cᵢᵢ > 0 y Cᵢᵢ + Cⱼⱼ − 2Cᵢⱼ > 0 (⟺ µ(vᵢ,vⱼ) > 0).
    let mut points_distinct = true;
    'outer: for i in 0..m {
        if field.sign(&c[i][i]) <= 0 {
            points_distinct = false;
            break;
        }
        for j in (i + 1)..m {
            // Cᵢᵢ + Cⱼⱼ − 2Cᵢⱼ.
            let two_cij = field.add(&c[i][j], &c[i][j]);
            let diff = field.sub(&field.add(&c[i][i], &c[j][j]), &two_cij);
            if field.sign(&diff) <= 0 {
                points_distinct = false;
                break 'outer;
            }
        }
    }

    let realizable = psd && rank_le && points_distinct;
    EmbeddingCert {
        dim: m,
        target_rank,
        charpoly,
        charpoly_signs,
        psd,
        rank_le,
        points_distinct,
        realizable,
    }
}

/// Certifica el embedding de una solución exacta verificada (reusa su
/// cuerpo `Q(α)` y su vector `y`).
pub fn certify_solution(
    g: &Coloring,
    sol: &VerifiedSolution,
    target_rank: usize,
) -> EmbeddingCert {
    certify_embedding(&sol.field, g, &sol.y, target_rank)
}

// ─────────────────────────── internos exactos ─────────────────────────

/// Matriz `C` `(n−1)×(n−1)` de S–Ö Thm 11 (fila-mayor) sobre `field`.
/// Punto de referencia = último vértice `n−1`. `Cᵢⱼ = G(i,n−1) +
/// G(j,n−1) − G(i,j)` con `G(a,b) = y[color(a,b)]` (`0` si `a=b`).
fn build_c_matrix(field: &NumberField, g: &Coloring, y: &[AlgNum]) -> Vec<Vec<AlgNum>> {
    let n = g.n();
    assert!(n >= 2, "C requiere n ⩾ 2");
    let m = n - 1;
    let refp = n - 1;
    let zero = field.from_rational(BigRational::zero());
    // sqd(a, b) = distancia² exacta entre los puntos a y b (0 en diagonal).
    let sqd = |a: usize, b: usize| -> AlgNum {
        if a == b {
            zero.clone()
        } else {
            y[g.color(a, b) as usize].clone()
        }
    };
    let mut c = vec![vec![zero.clone(); m]; m];
    for (i, row) in c.iter_mut().enumerate() {
        let gin = sqd(i, refp);
        for (j, cell) in row.iter_mut().enumerate() {
            let gjn = sqd(j, refp);
            let gij = sqd(i, j);
            // Cᵢⱼ = G(i,ref) + G(j,ref) − G(i,j).
            *cell = field.sub(&field.add(&gin, &gjn), &gij);
        }
    }
    c
}

/// Producto de matrices `a·b` sobre `field`.
fn matmul(field: &NumberField, a: &[Vec<AlgNum>], b: &[Vec<AlgNum>]) -> Vec<Vec<AlgNum>> {
    let m = a.len();
    let zero = field.from_rational(BigRational::zero());
    let mut r = vec![vec![zero.clone(); m]; m];
    for i in 0..m {
        for j in 0..m {
            let mut acc = zero.clone();
            for (k, brow) in b.iter().enumerate() {
                acc = field.add(&acc, &field.mul(&a[i][k], &brow[j]));
            }
            r[i][j] = acc;
        }
    }
    r
}

/// Traza de `a` sobre `field`.
fn trace(field: &NumberField, a: &[Vec<AlgNum>]) -> AlgNum {
    let mut t = field.from_rational(BigRational::zero());
    for (i, row) in a.iter().enumerate() {
        t = field.add(&t, &row[i]);
    }
    t
}

/// Polinomio característico de `c` por Faddeev–LeVerrier sobre `field`:
/// devuelve `[a₀, …, a_m]` ascendente con `a_m = 1`.
///
/// Recurrencia (mónica): `M₁ = I`, `a_{m−1} = −tr(A·M₁)`; para `k=2..m`,
/// `Mₖ = A·M_{k−1} + a_{m−k+1}·I` y `a_{m−k} = −(1/k)·tr(A·Mₖ)`. Sólo
/// operaciones de cuerpo (la única división es por el entero `k`).
fn charpoly_faddeev_leverrier(field: &NumberField, c: &[Vec<AlgNum>]) -> Vec<AlgNum> {
    let m = c.len();
    let one = field.from_rational(BigRational::one());
    let zero = field.from_rational(BigRational::zero());
    let mut a = vec![zero.clone(); m + 1];
    a[m] = one.clone();
    if m == 0 {
        return a; // p(λ) = 1 (matriz 0×0)
    }
    // M = M₁ = I.
    let mut mmat: Vec<Vec<AlgNum>> = (0..m)
        .map(|i| (0..m).map(|j| if i == j { one.clone() } else { zero.clone() }).collect())
        .collect();
    for k in 1..=m {
        // AM = A·Mₖ.
        let am = matmul(field, c, &mmat);
        let t = trace(field, &am);
        // a_{m−k} = −(1/k)·tr(AM).
        let inv_k = BigRational::new(BigInt::from(-1), BigInt::from(k as i64));
        a[m - k] = field.mul_rat(&t, &inv_k);
        if k < m {
            // M_{k+1} = AM + a_{m−k}·I.
            let coef = a[m - k].clone();
            for (i, row) in am.iter().enumerate() {
                for (j, val) in row.iter().enumerate() {
                    mmat[i][j] = if i == j {
                        field.add(val, &coef)
                    } else {
                        val.clone()
                    };
                }
            }
        }
    }
    a
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::algnum::IntPoly;
    use crate::colorgraph::{eidx, num_edges, Coloring};
    use crate::dyadic::{Dyadic, DyInterval};

    // ── constructores de cuerpo ──────────────────────────────────────

    fn qfield() -> NumberField {
        NumberField::rationals()
    }

    /// `Q(√d)` (d > 0, no cuadrado): minpoly `t² − d`, raíz `+√d`.
    fn sqrt_field(d: i64) -> NumberField {
        let mp = IntPoly::from_i64(&[-d, 0, 1]);
        // intervalo entero que aísla +√d: (floor√d, floor√d + 1).
        let lo = (d as f64).sqrt().floor() as i64;
        let hint = DyInterval::new(Dyadic::from_int(lo), Dyadic::from_int(lo + 1));
        NumberField::new(mp, hint).expect("Q(√d) válido")
    }

    /// `Q(cos 2π/7)`: minpoly `8t³ + 4t² − 4t − 1`, raíz `≈ 0.6235`.
    fn heptagon_field() -> NumberField {
        let mp = IntPoly::from_i64(&[-1, -4, 4, 8]);
        let hint = DyInterval::new(
            Dyadic::from_ratio_pow2(1, 1), // 1/2
            Dyadic::from_ratio_pow2(3, 2), // 3/4
        );
        NumberField::new(mp, hint).expect("Q(cos2π/7) válido")
    }

    /// Elemento de `field` desde coeficientes `(num, den)` ascendentes.
    fn alg(field: &NumberField, rats: &[(i64, i64)]) -> AlgNum {
        let mut coeffs: Vec<BigRational> = rats
            .iter()
            .map(|&(n, d)| BigRational::new(n.into(), d.into()))
            .collect();
        coeffs.resize(field.degree(), BigRational::zero());
        AlgNum { coeffs }
    }

    // ── coloring de un n-ágono (+ centro opcional) por paso ───────────
    //
    // `step_color[j-1]` = color del paso `j = 1..=m/2`; el centro (último
    // vértice, si `center_color` presente) es la referencia de `C`.

    fn ngon_coloring(m: usize, center_color: Option<u8>) -> Coloring {
        let verts = m;
        let n = verts + usize::from(center_color.is_some());
        let mut v = vec![0u8; num_edges(n)];
        for i in 1..n {
            for j in 0..i {
                let c = if i >= verts || j >= verts {
                    center_color.expect("centro")
                } else {
                    let diff = i.abs_diff(j);
                    let step = diff.min(m - diff);
                    // color = step − 1 (paso 1 → color 0, …)
                    (step - 1) as u8
                };
                v[eidx(i, j)] = c;
            }
        }
        Coloring::from_vec(n, v)
    }

    // ── fixtures realizables (planares, rank 2) ───────────────────────

    /// R6⁺: hexágono de circunradio 1 + centro (7 puntos, Q).
    /// pasos 1/2/3 → dist² 1/3/4; radio → 1.
    fn r6_plus() -> (NumberField, Coloring, Vec<AlgNum>) {
        let f = qfield();
        // colores: paso1→0 (dist²1), paso2→1 (3), paso3→2 (4), radio→0.
        let g = ngon_coloring(6, Some(0));
        let y = vec![alg(&f, &[(1, 1)]), alg(&f, &[(3, 1)]), alg(&f, &[(4, 1)])];
        (f, g, y)
    }

    /// R7: heptágono de circunradio 1 (7 puntos, Q(cos2π/7), grado 3).
    fn r7() -> (NumberField, Coloring, Vec<AlgNum>) {
        let f = heptagon_field();
        let g = ngon_coloring(7, None);
        // dist² paso1 = 2−2α, paso2 = 4−4α², paso3 = 1+2α+4α².
        let y = vec![
            alg(&f, &[(2, 1), (-2, 1), (0, 1)]),
            alg(&f, &[(4, 1), (0, 1), (-4, 1)]),
            alg(&f, &[(1, 1), (2, 1), (4, 1)]),
        ];
        (f, g, y)
    }

    /// Octágono regular de circunradio 1 (8 puntos, 4 dist², Q(√2)).
    /// E8(4): pasos 1/2/3/4 → 2−√2 / 2 / 2+√2 / 4.
    fn octagon() -> (NumberField, Coloring, Vec<AlgNum>) {
        let f = sqrt_field(2);
        let g = ngon_coloring(8, None);
        let y = vec![
            alg(&f, &[(2, 1), (-1, 1)]), // paso1: 2 − √2
            alg(&f, &[(2, 1), (0, 1)]),  // paso2: 2
            alg(&f, &[(2, 1), (1, 1)]),  // paso3: 2 + √2
            alg(&f, &[(4, 1), (0, 1)]),  // paso4: 4
        ];
        (f, g, y)
    }

    /// Pentágono regular de circunradio 1 + centro (6 puntos, Q(√5)).
    /// pasos 1/2 → (5−√5)/2 / (5+√5)/2; radio → 1.
    fn pentagon_center() -> (NumberField, Coloring, Vec<AlgNum>) {
        let f = sqrt_field(5);
        // colores: paso1→0, paso2→1, radio→2.
        let g = ngon_coloring(5, Some(2));
        let y = vec![
            alg(&f, &[(5, 2), (-1, 2)]), // (5 − √5)/2
            alg(&f, &[(5, 2), (1, 2)]),  // (5 + √5)/2
            alg(&f, &[(1, 1), (0, 1)]),  // radio² = 1
        ];
        (f, g, y)
    }

    // ── realizabilidad ────────────────────────────────────────────────

    fn assert_planar_realizable(f: &NumberField, g: &Coloring, y: &[AlgNum]) {
        let cert = certify_embedding(f, g, y, 2);
        assert_eq!(cert.dim, g.n() - 1, "orden de C = n−1");
        assert!(cert.psd, "debe ser PSD");
        assert!(cert.rank_le, "rank ⩽ 2 (planar)");
        assert!(cert.points_distinct, "puntos distintos");
        assert!(cert.realizable, "realizable");
        // char-poly: a_m = 1 y sólo los 3 de cabeza no nulos (rank 2).
        let m = cert.dim;
        assert_eq!(cert.charpoly_signs[m], 1, "líder mónico > 0");
        for j in 0..(m - 2) {
            assert_eq!(cert.charpoly_signs[j], 0, "coef λ^{j} nulo (rank 2)");
        }
        assert_ne!(cert.charpoly_signs[m - 2], 0, "coef λ^(m−2) no nulo");
    }

    #[test]
    fn r6_plus_realizable() {
        let (f, g, y) = r6_plus();
        assert_planar_realizable(&f, &g, &y);
    }

    #[test]
    fn r7_realizable() {
        let (f, g, y) = r7();
        assert_planar_realizable(&f, &g, &y);
    }

    #[test]
    fn octagon_e8_realizable() {
        let (f, g, y) = octagon();
        assert_eq!(g.n(), 8);
        assert_eq!(g.num_colors(), 4, "E8(4): 4 distancias");
        assert_planar_realizable(&f, &g, &y);
    }

    #[test]
    fn pentagon_center_realizable() {
        let (f, g, y) = pentagon_center();
        assert_planar_realizable(&f, &g, &y);
    }

    // ── rechazos ──────────────────────────────────────────────────────

    /// 3 puntos con dist² (0,1)=1,(0,2)=1,(1,2)=100: viola desigualdad
    /// triangular ⇒ `C` indefinida ⇒ NO PSD ⇒ no realizable.
    #[test]
    fn triangle_violation_not_psd() {
        let f = qfield();
        // colores: 0 → dist² 100 (arista 1-2), 1 → dist² 1 (aristas al 0).
        let mut v = vec![0u8; num_edges(3)];
        v[eidx(1, 0)] = 1;
        v[eidx(2, 0)] = 1;
        v[eidx(2, 1)] = 0;
        let g = Coloring::from_vec(3, v);
        let y = vec![alg(&f, &[(100, 1)]), alg(&f, &[(1, 1)])];
        let cert = certify_embedding(&f, &g, &y, 2);
        assert!(!cert.psd, "matriz indefinida no es PSD");
        assert!(!cert.realizable);
    }

    /// Tetraedro regular: 4 puntos equidistantes (dist² 1). PSD pero
    /// rank 3 ⇒ NO embebe en el plano (rank ⩽ 2 falla).
    #[test]
    fn tetrahedron_rank_too_high() {
        let f = qfield();
        // K4 con todas las aristas iguales (dist² = 1): tetraedro regular.
        let g = Coloring::from_vec(4, vec![0u8; num_edges(4)]);
        let y = vec![alg(&f, &[(1, 1)])];
        let cert = certify_embedding(&f, &g, &y, 2);
        assert!(cert.psd, "el tetraedro regular es PSD");
        assert!(!cert.rank_le, "rank 3 > 2");
        assert!(!cert.realizable, "no embebe en el plano");
        // en R³ sí es realizable:
        let cert3 = certify_embedding(&f, &g, &y, 3);
        assert!(cert3.realizable, "realizable en R³");
    }
}
