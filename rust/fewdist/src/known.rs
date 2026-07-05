//! Configuraciones realizables conocidas → edge-colorings exactos.
//!
//! Insumo del plan de verificación V2 (soundness de filtros): las 15
//! clases de E₈(4) y las 4 de E₉(4), con colorings derivados de las
//! coordenadas exactas de los JSON de literatura verificados:
//! - `132/literature/eight_point_four_distance.json` (Shinohara 2008,
//!   Thm 1.2(a); 16 entradas = 15 clases, `A9-del-tip ≅
//!   B9-del-hexvertex-far` contada una vez),
//! - `132/literature/nine_point_four_distance.json` (Erdős–Fishburn
//!   1996, Thm 1).
//!
//! Derivación por familia de coordenadas (aritmética exacta `distgeom`):
//! - retícula triangular `(a,b)`: distancia² = norma de Loeschian
//!   `a²+ab+b²` (`distgeom::lattice::norm`), enteros exactos;
//! - coordenadas en `Q(√3)` o `Q(√2)`: `distgeom::point::Point::sqdist`
//!   sobre `QuadExt`, comparación por signo exacto de la diferencia;
//! - polígonos regulares con cuerpos cúbicos (R₇⁺, R₉, R₉−1): el
//!   coloring sale de la estructura de órbitas — la clase del par
//!   `{i,j}` es el paso `min(|i−j|, m−|i−j|)`, con cuerdas
//!   `2·sin(jπ/m)` estrictamente crecientes en `j`, y para R₇⁺ el radio
//!   es distinto de toda cuerda (certificado por minpoly en el JSON).
//!   DECISIÓN documentada en el README: esas coordenadas viven fuera de
//!   toda `Q(√d)` y no son representables con `distgeom::quadext`.
//!
//! Convención de colores: clase `0` = distancia MAYOR (diámetro),
//! decreciente de ahí en más — igual que los perfiles de los JSON.

use crate::colorgraph::{eidx, num_edges, Coloring};
use distgeom::lattice::{norm, sub};
use distgeom::point::Point;
use distgeom::quadext::QuadExt;

/// Configuración conocida: id del JSON de literatura, coloring derivado
/// y perfil de multiplicidades por distancia decreciente (derivado).
pub struct KnownConfig {
    pub id: &'static str,
    pub coloring: Coloring,
    pub profile: Vec<usize>,
}

/// Coloring desde la lista de distancias² exactas (indexada por `eidx`),
/// con clases ordenadas por distancia DECRECIENTE vía `key_cmp`.
fn coloring_from_sqdists<T: Clone>(
    n: usize,
    sqd: &[T],
    key_cmp: impl Fn(&T, &T) -> std::cmp::Ordering,
) -> (Coloring, Vec<usize>) {
    assert_eq!(sqd.len(), num_edges(n));
    let mut classes: Vec<T> = Vec::new();
    for d in sqd {
        if !classes
            .iter()
            .any(|c| key_cmp(c, d) == std::cmp::Ordering::Equal)
        {
            classes.push(d.clone());
        }
    }
    classes.sort_by(|a, b| key_cmp(b, a)); // decreciente
    let v: Vec<u8> = sqd
        .iter()
        .map(|d| {
            classes
                .iter()
                .position(|c| key_cmp(c, d) == std::cmp::Ordering::Equal)
                .unwrap() as u8
        })
        .collect();
    let mut profile = vec![0usize; classes.len()];
    for &c in &v {
        profile[c as usize] += 1;
    }
    (Coloring::from_vec(n, v), profile)
}

/// Config desde puntos de la retícula triangular (normas de Loeschian).
fn from_lattice(id: &'static str, pts: &[(i64, i64)]) -> KnownConfig {
    let n = pts.len();
    let mut sqd = Vec::with_capacity(num_edges(n));
    for i in 1..n {
        for j in 0..i {
            let d2 = norm(sub(pts[i], pts[j]));
            assert!(d2 > 0, "puntos repetidos en {id}");
            sqd.push(d2);
        }
    }
    let (coloring, profile) = coloring_from_sqdists(n, &sqd, i64::cmp);
    KnownConfig {
        id,
        coloring,
        profile,
    }
}

/// Config desde puntos con coordenadas exactas en `Q(√d)`.
fn from_points(id: &'static str, pts: &[Point]) -> KnownConfig {
    let n = pts.len();
    let mut sqd = Vec::with_capacity(num_edges(n));
    for i in 1..n {
        for j in 0..i {
            let d2 = pts[i].sqdist(&pts[j]);
            assert!(!d2.is_zero(), "puntos repetidos en {id}");
            sqd.push(d2);
        }
    }
    let (coloring, profile) = coloring_from_sqdists(n, &sqd, |a, b| (a.clone() - b.clone()).sign());
    KnownConfig {
        id,
        coloring,
        profile,
    }
}

/// Punto `(xr + xs·√d, yr + ys·√d)` con racionales `(num, den)`.
fn qpoint(d: i64, row: &[i64; 8]) -> Point {
    let [xrn, xrd, xsn, xsd, yrn, yrd, ysn, ysd] = *row;
    Point::new(vec![
        QuadExt::new_quad(xrn, xrd, xsn, xsd, d),
        QuadExt::new_quad(yrn, yrd, ysn, ysd, d),
    ])
}

fn from_qpoints(id: &'static str, d: i64, rows: &[[i64; 8]]) -> KnownConfig {
    let pts: Vec<Point> = rows.iter().map(|r| qpoint(d, r)).collect();
    from_points(id, &pts)
}

/// Coloring de un subconjunto `verts` de vértices del m-ágono regular
/// (+ centro opcional), por clases de paso. `color_of_step[j]` asigna la
/// clase (por distancia decreciente) al paso `j = 1..=m/2`;
/// `center_color` es la clase del radio si hay centro.
fn from_ngon_steps(
    id: &'static str,
    m: usize,
    verts: &[usize],
    color_of_step: &[u8],
    center_color: Option<u8>,
) -> KnownConfig {
    let n = verts.len() + usize::from(center_color.is_some());
    let mut v = vec![0u8; num_edges(n)];
    for i in 1..n {
        for j in 0..i {
            let c = if i < verts.len() {
                let diff = verts[i].abs_diff(verts[j]);
                let step = diff.min(m - diff);
                color_of_step[step - 1]
            } else {
                center_color.expect("i = centro solo si hay centro")
            };
            v[eidx(i, j)] = c;
        }
    }
    let coloring = Coloring::from_vec(n, v);
    let mut profile = vec![0usize; coloring.num_colors()];
    for &c in coloring.vec() {
        profile[c as usize] += 1;
    }
    KnownConfig {
        id,
        coloring,
        profile,
    }
}

/// Las 16 entradas de `eight_point_four_distance.json` (15 clases de
/// similitud: `A9-del-tip ≅ B9-del-hexvertex-far`).
pub fn e8_configs() -> Vec<KnownConfig> {
    // R8: octógono regular, coordenadas exactas en Q(√2):
    // (cos(πj/4), sin(πj/4)), j = 0..7.
    let mut out = vec![from_qpoints(
        "R8",
        2,
        &[
            [1, 1, 0, 1, 0, 1, 0, 1],   // (1, 0)
            [0, 1, 1, 2, 0, 1, 1, 2],   // (√2/2, √2/2)
            [0, 1, 0, 1, 1, 1, 0, 1],   // (0, 1)
            [0, 1, -1, 2, 0, 1, 1, 2],  // (−√2/2, √2/2)
            [-1, 1, 0, 1, 0, 1, 0, 1],  // (−1, 0)
            [0, 1, -1, 2, 0, 1, -1, 2], // (−√2/2, −√2/2)
            [0, 1, 0, 1, -1, 1, 0, 1],  // (0, −1)
            [0, 1, 1, 2, 0, 1, -1, 2],  // (√2/2, −√2/2)
        ],
    )];

    // R7+: heptágono regular + centro. Distancias decrecientes:
    // paso 3, paso 2, radio, paso 1 (orden certificado en el JSON).
    out.push(from_ngon_steps(
        "R7plus",
        7,
        &[0, 1, 2, 3, 4, 5, 6],
        &[3, 1, 0], // paso 1 → clase 3, paso 2 → 1, paso 3 → 0
        Some(2),    // radio → clase 2
    ));

    // SQ4 (Shinohara Fig. 1(e)): cuadrado unitario + 4 ápices de
    // triángulos equiláteros externos; coordenadas exactas en Q(√3).
    out.push(from_qpoints(
        "SQ4",
        3,
        &[
            [1, 2, 0, 1, 1, 2, 0, 1],   // (1/2, 1/2)
            [-1, 2, 0, 1, 1, 2, 0, 1],  // (−1/2, 1/2)
            [1, 2, 0, 1, -1, 2, 0, 1],  // (1/2, −1/2)
            [-1, 2, 0, 1, -1, 2, 0, 1], // (−1/2, −1/2)
            [0, 1, 0, 1, 1, 2, 1, 2],   // (0, 1/2 + √3/2)
            [0, 1, 0, 1, -1, 2, -1, 2], // (0, −1/2 − √3/2)
            [1, 2, 1, 2, 0, 1, 0, 1],   // (1/2 + √3/2, 0)
            [-1, 2, -1, 2, 0, 1, 0, 1], // (−1/2 − √3/2, 0)
        ],
    ));

    // R9−1: nonágono regular menos un vértice (paso j → clase 4−j).
    out.push(from_ngon_steps(
        "R9-1",
        9,
        &[1, 2, 3, 4, 5, 6, 7, 8],
        &[3, 2, 1, 0],
        None,
    ));

    // Borrados de vértice de B9 y A9 (retícula triangular, JSON).
    for (id, pts) in [
        (
            "B9-del-center",
            [
                (1, 0),
                (0, 1),
                (-1, 1),
                (-1, 0),
                (0, -1),
                (1, -1),
                (1, 1),
                (2, -1),
            ],
        ),
        (
            "B9-del-axialvertex-near",
            [
                (0, 0),
                (0, 1),
                (-1, 1),
                (-1, 0),
                (0, -1),
                (1, -1),
                (1, 1),
                (2, -1),
            ],
        ),
        (
            "B9-del-hexvertex-adj1",
            [
                (0, 0),
                (1, 0),
                (-1, 1),
                (-1, 0),
                (0, -1),
                (1, -1),
                (1, 1),
                (2, -1),
            ],
        ),
        (
            "B9-del-hexvertex-far",
            [
                (0, 0),
                (1, 0),
                (0, 1),
                (-1, 0),
                (0, -1),
                (1, -1),
                (1, 1),
                (2, -1),
            ],
        ),
        (
            "B9-del-axialvertex-opposite",
            [
                (0, 0),
                (1, 0),
                (0, 1),
                (-1, 1),
                (0, -1),
                (1, -1),
                (1, 1),
                (2, -1),
            ],
        ),
        (
            "B9-del-starpoint",
            [
                (0, 0),
                (1, 0),
                (0, 1),
                (-1, 1),
                (-1, 0),
                (0, -1),
                (1, -1),
                (2, -1),
            ],
        ),
        (
            "A9-del-corner",
            [
                (0, 1),
                (1, -2),
                (1, -1),
                (1, 0),
                (2, -2),
                (2, -1),
                (2, 0),
                (3, -1),
            ],
        ),
        (
            "A9-del-tip",
            [
                (0, 0),
                (1, -2),
                (1, -1),
                (1, 0),
                (2, -2),
                (2, -1),
                (2, 0),
                (3, -1),
            ],
        ),
        (
            "A9-del-inner",
            [
                (0, 0),
                (0, 1),
                (1, -2),
                (1, 0),
                (2, -2),
                (2, -1),
                (2, 0),
                (3, -1),
            ],
        ),
    ] {
        out.push(from_lattice(id, &pts));
    }

    // Borrados de vértice de T9 (tres triángulos equiláteros
    // concéntricos; coordenadas exactas en Q(√3), JSON).
    let t9_inner: [[i64; 8]; 3] = [
        [0, 1, 0, 1, -1, 1, 0, 1], // (0, −1)
        [0, 1, 1, 2, 1, 2, 0, 1],  // (√3/2, 1/2)
        [0, 1, -1, 2, 1, 2, 0, 1], // (−√3/2, 1/2)
    ];
    let t9_mid: [[i64; 8]; 3] = [
        [0, 1, 0, 1, -1, 1, -1, 1], // (0, −1 − √3)
        [3, 2, 1, 2, 1, 2, 1, 2],   // (3/2 + √3/2, 1/2 + √3/2)
        [-3, 2, -1, 2, 1, 2, 1, 2], // (−3/2 − √3/2, 1/2 + √3/2)
    ];
    let t9_big: [[i64; 8]; 3] = [
        [0, 1, 0, 1, 2, 1, 1, 1],   // (0, 2 + √3)
        [3, 2, 1, 1, -1, 1, -1, 2], // (3/2 + √3, −1 − √3/2)
        [-3, 2, -1, 1, -1, 1, -1, 2],
    ];
    let mut inner_del: Vec<[i64; 8]> = vec![t9_inner[1], t9_inner[2]];
    inner_del.extend_from_slice(&t9_mid);
    inner_del.extend_from_slice(&t9_big);
    out.push(from_qpoints("T9-del-inner", 3, &inner_del));
    let mut mid_del: Vec<[i64; 8]> = vec![t9_inner[0], t9_inner[1], t9_inner[2]];
    mid_del.extend_from_slice(&t9_mid[1..]);
    mid_del.extend_from_slice(&t9_big);
    out.push(from_qpoints("T9-del-intermediate", 3, &mid_del));
    let mut big_del: Vec<[i64; 8]> = vec![t9_inner[0], t9_inner[1], t9_inner[2]];
    big_del.extend_from_slice(&t9_mid);
    big_del.extend_from_slice(&t9_big[1..]);
    out.push(from_qpoints("T9-del-big", 3, &big_del));

    out
}

/// Las 2 clases de E₇(3) (D4 primaria; verdad matemática de V3):
/// R₇ (heptágono regular) y R₆⁺ (hexágono regular + centro).
pub fn e7_configs() -> Vec<KnownConfig> {
    vec![
        // R7: cuerdas 2·sin(jπ/7) crecientes en el paso j = 1..3
        // (paso 3 = diámetro → clase 0).
        from_ngon_steps("R7", 7, &[0, 1, 2, 3, 4, 5, 6], &[2, 1, 0], None),
        // R6+: hexágono de lado 1 + centro. Distancias: 2 (opuestos,
        // paso 3) > √3 (paso 2) > 1 (paso 1 = lado = radio): el radio
        // comparte clase con el paso 1.
        from_ngon_steps("R6plus", 6, &[0, 1, 2, 3, 4, 5], &[2, 1, 0], Some(2)),
    ]
}

/// Las 4 clases de `nine_point_four_distance.json` (E-F 1996, Thm 1).
pub fn e9_configs() -> Vec<KnownConfig> {
    // R9: nonágono regular (paso j → clase 4−j; cuerdas crecientes).
    let mut out = vec![from_ngon_steps(
        "R9",
        9,
        &[0, 1, 2, 3, 4, 5, 6, 7, 8],
        &[3, 2, 1, 0],
        None,
    )];

    // B y A: retícula triangular (JSON).
    out.push(from_lattice(
        "B",
        &[
            (0, 0),
            (1, 0),
            (0, 1),
            (-1, 1),
            (-1, 0),
            (0, -1),
            (1, -1),
            (1, 1),
            (2, -1),
        ],
    ));
    out.push(from_lattice(
        "A",
        &[
            (0, 0),
            (0, 1),
            (1, -2),
            (1, -1),
            (1, 0),
            (2, -2),
            (2, -1),
            (2, 0),
            (3, -1),
        ],
    ));

    // T: tres triángulos equiláteros concéntricos, Q(√3) (JSON).
    out.push(from_qpoints(
        "T",
        3,
        &[
            [0, 1, 0, 1, -1, 1, 0, 1],    // (0, −1)
            [0, 1, 1, 2, 1, 2, 0, 1],     // (√3/2, 1/2)
            [0, 1, -1, 2, 1, 2, 0, 1],    // (−√3/2, 1/2)
            [0, 1, 0, 1, -1, 1, -1, 1],   // (0, −1 − √3)
            [3, 2, 1, 2, 1, 2, 1, 2],     // (3/2 + √3/2, 1/2 + √3/2)
            [-3, 2, -1, 2, 1, 2, 1, 2],   // (−3/2 − √3/2, 1/2 + √3/2)
            [0, 1, 0, 1, 2, 1, 1, 1],     // (0, 2 + √3)
            [3, 2, 1, 1, -1, 1, -1, 2],   // (3/2 + √3, −1 − √3/2)
            [-3, 2, -1, 1, -1, 1, -1, 2], // (−3/2 − √3, −1 − √3/2)
        ],
    ));

    out
}
