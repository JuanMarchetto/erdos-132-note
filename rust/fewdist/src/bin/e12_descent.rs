//! Descenso n=12 ∧ k=6 (paso 3, E5 — diseño `phase-c-design.md` §2.7;
//! contrato §5). Extensión coordinate-free de un punto sobre cada clase
//! base `K ∈ E₁₁(5)` en ventana T2.
//!
//! ```text
//! e12_descent --self-check          # análogo sintético s=3, n=5 (smoke)
//! ```
//!
//! El cliente real (las clases realizables de E₁₁(5) del nivel 11) se
//! conecta en el paso 4, cuando el `leafdata` de nivel 11 aporta las
//! `BaseClass` (coloring + cuerpo `Q(α)` + `y(α)`); este bin ya ejecuta el
//! motor de descenso completo (`extend12::descend`: enumeración de socio ×
//! asignación, poda `CM₄` cerrada, `z` cuadrático en la torre `Q(α)(√disc)`
//! y certificado char-poly PSD∧rango≤2) sobre un análogo sintético con
//! respuesta verificable, como smoke de la corrida.
//!
//! Corridas largas (presupuesto de máquina del proyecto):
//!
//! ```text
//! nice -n 19 taskset -c 0-11 cargo run -p fewdist --release --bin e12_descent -- --self-check
//! ```
//!
//! Sin matemática en el bin: sólo CLI + IO + llamadas a la lib.

use std::process::ExitCode;

use fewdist::algnum::{AlgNum, NumberField};
use fewdist::colorgraph::{eidx, num_edges, Coloring};
use fewdist::extend12::{
    descend, descent_to_json, n10_bases, real_r11_base, BaseClass, DescentOpts, DescentReport,
};
use num_bigint::BigInt;
use num_rational::BigRational;

/// Análogo sintético s=3, n=5: `K = {(0,0),(0,1),(0,2),(2,1)}`, distancias²
/// `{1,4,5}` (cada una mult 2). Su extensión a perfil `(1,3,3,3)` es la
/// vuelta al 5-punto `{…,(2,0)}` con diámetro² 8 (único).
fn synthetic_base() -> BaseClass {
    let pts: [(i64, i64); 4] = [(0, 0), (0, 1), (0, 2), (2, 1)];
    let sqd = |a: (i64, i64), b: (i64, i64)| (a.0 - b.0).pow(2) + (a.1 - b.1).pow(2);
    let color_of = |d: i64| -> u8 {
        match d {
            1 => 0,
            4 => 1,
            5 => 2,
            _ => unreachable!("dist² fuera de K: {d}"),
        }
    };
    let n = pts.len();
    let field = NumberField::rationals();
    let mut vec = vec![0u8; num_edges(n)];
    for i in 1..n {
        for j in 0..i {
            vec[eidx(i, j)] = color_of(sqd(pts[i], pts[j]));
        }
    }
    let coloring = Coloring::from_vec(n, vec);
    let ycolors = [1i64, 4, 5];
    let y: Vec<AlgNum> = ycolors
        .iter()
        .map(|&d| field.from_rational(BigRational::from(BigInt::from(d))))
        .collect();
    let mut counts = vec![0usize; ycolors.len()];
    for &c in coloring.vec() {
        counts[c as usize] += 1;
    }
    let mut class_order: Vec<u8> = (0..ycolors.len() as u8).collect();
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

/// Evaluación f64 NO vinculante (sólo sanity, nunca ruta de decisión) de un
/// `AlgNum` en `α`: `Σ coeffs[k]·α^k`.
fn eval_f64(coeffs: &[BigRational], alpha: f64) -> f64 {
    coeffs
        .iter()
        .rev()
        .fold(0.0_f64, |acc, c| acc * alpha + ratio_to_f64(c))
}

fn ratio_to_f64(q: &BigRational) -> f64 {
    let n: f64 = q.numer().to_string().parse().unwrap_or(f64::NAN);
    let d: f64 = q.denom().to_string().parse().unwrap_or(f64::NAN);
    n / d
}

/// Corre el descenso real sobre R11 (perfil target `(1,13⁵)`), imprime el
/// JSON del reporte y un resumen legible; devuelve el `DescentReport`.
fn run_r11() -> fewdist::extend12::DescentReport {
    let base = real_r11_base();

    // Sanity f64 (NO vinculante): y_s(α) ≈ 4 sin²(sπ/11); conteos de color.
    let alpha: f64 = 1.682_507_065_662_362;
    eprintln!("R11 sanity (f64, NO vinculante):");
    for (c, ys) in base.y.iter().enumerate() {
        let s = (c + 1) as f64;
        let got = eval_f64(&ys.coeffs, alpha);
        let want = 4.0 * (s * std::f64::consts::PI / 11.0).sin().powi(2);
        eprintln!(
            "  y{} = {:.6}  (4 sin²({}π/11) = {:.6}, |Δ| = {:.2e})",
            c + 1,
            got,
            c + 1,
            want,
            (got - want).abs()
        );
    }
    let mut counts = [0usize; 5];
    for &c in base.coloring.vec() {
        counts[c as usize] += 1;
    }
    eprintln!("  conteos de color = {counts:?} (esperado [11,11,11,11,11])");
    eprintln!("  class_order = {:?}  profile = {:?}", base.class_order, base.profile);

    // target (1,13⁵) ⇒ target_class_total = 13, a_c = 13 − 11 = 2.
    let opts = DescentOpts {
        target_class_total: 13,
        seed: 1,
    };
    let t0 = std::time::Instant::now();
    let report = descend(&base, &opts);
    let elapsed = t0.elapsed();

    println!("{}", descent_to_json(&report));
    eprintln!(
        "R11 descenso: survivors={} partners={} asignaciones={} podas_CM4={} z_cand={} tiempo={:.2?}",
        report.survivors.len(),
        report.partners_tried,
        report.assignments_enumerated,
        report.pruned_cm4_closed,
        report.z_candidates,
        elapsed
    );
    if report.survivors.is_empty() {
        eprintln!("VEREDICTO: 0 survivors ⇒ n=12 ∧ k=6 CERRADO (no hay 12-point 5-distance set con perfil (1,13⁵)).");
    } else {
        eprintln!("HALLAZGO: {} survivor(s) — NO es 0, requiere análisis:", report.survivors.len());
        for (idx, s) in report.survivors.iter().enumerate() {
            let zf = eval_f64(&s.z.a.coeffs, alpha);
            let bf = eval_f64(&s.z.b.coeffs, alpha);
            let wf = eval_f64(&s.z.w.coeffs, alpha);
            let zval = zf + bf * wf.max(0.0).sqrt();
            eprintln!(
                "  survivor #{idx}: partner={} assignment={:?} z≈{:.6} charpoly_len={}",
                s.partner, s.assignment, zval, s.charpoly12.len()
            );
        }
    }
    report
}

/// Descenso INCONDICIONAL n=10 sobre las cuatro clases de `E₉(4)`
/// (Erdős–Fishburn 1996 Theorem 1), target de fallo `(1,11,11,11,11)` ⇒
/// `target_class_total = 11`. Imprime survivors por clase + total + veredicto.
/// Devuelve `true` si el total de survivors es 0 (n=10 cerrado sin Wei 2012).
fn run_n10() -> bool {
    let names = ["R9", "B", "A", "T"];
    let bases = n10_bases();
    let opts = DescentOpts {
        target_class_total: 11,
        seed: 1,
    };
    eprintln!("Ruta n=10 INCONDICIONAL (E-F 1996, sin Wei 2012). Target de fallo (1,11,11,11,11).");
    eprintln!("Perfil forzado ⇒ target_class_total = 11 por clase vieja de E₉(4).\n");

    // Sanity f64 (NO vinculante) de las distancias² por clase.
    let alpha_r9: f64 = 1.532_088_886_237_956; // 2cos(2π/9)
    let sqrt3: f64 = 1.732_050_807_568_877;
    eprintln!("Sanity f64 (NO vinculante) de las distancias² por clase:");
    for (name, base) in names.iter().zip(bases.iter()) {
        let mut counts = vec![0usize; base.y.len()];
        for &c in base.coloring.vec() {
            counts[c as usize] += 1;
        }
        let alpha = if *name == "R9" {
            alpha_r9
        } else if *name == "T" {
            sqrt3
        } else {
            0.0 // clases reticulares: cuerpo Q, α irrelevante
        };
        let ys: Vec<String> = base
            .y
            .iter()
            .map(|y| format!("{:.4}", eval_f64(&y.coeffs, alpha)))
            .collect();
        eprintln!(
            "  {name}: conteos por color = {counts:?}  y² ≈ [{}]",
            ys.join(", ")
        );
    }
    // Chequeo puntual R9: y_s ≈ 4 sin²(sπ/9); T: y1 = 3, y2 = 6+3√3.
    let r9 = &bases[0];
    for (c, ys) in r9.y.iter().enumerate() {
        let got = eval_f64(&ys.coeffs, alpha_r9);
        let want = 4.0 * (((c + 1) as f64) * std::f64::consts::PI / 9.0).sin().powi(2);
        eprintln!(
            "    R9 y{} = {:.6}  (4 sin²({}π/9) = {:.6}, |Δ| = {:.2e})",
            c + 1,
            got,
            c + 1,
            want,
            (got - want).abs()
        );
    }
    eprintln!();

    let t0 = std::time::Instant::now();
    let mut total_survivors = 0usize;
    let mut reports: Vec<(&str, DescentReport)> = Vec::new();
    for (name, base) in names.iter().zip(bases.iter()) {
        let report = descend(base, &opts);
        println!("{}", descent_to_json(&report));
        total_survivors += report.survivors.len();
        reports.push((name, report));
    }
    let elapsed = t0.elapsed();

    eprintln!("Survivors por clase de E₉(4):");
    for (name, report) in &reports {
        let mut counts = [0usize; 4];
        for &c in bases[names.iter().position(|n| n == name).unwrap()]
            .coloring
            .vec()
        {
            counts[c as usize] += 1;
        }
        let a_c: Vec<i64> = counts.iter().map(|&m| 11 - m as i64).collect();
        eprintln!(
            "  {name}: survivors={} | a_c=11−m_c={:?} | skipped_by_count={} | partners={} asignaciones={} podas_CM4={} z_cand={}",
            report.survivors.len(),
            a_c,
            report.skipped_by_count,
            report.partners_tried,
            report.assignments_enumerated,
            report.pruned_cm4_closed,
            report.z_candidates,
        );
        if !report.survivors.is_empty() {
            for (idx, s) in report.survivors.iter().enumerate() {
                eprintln!(
                    "    survivor #{idx}: partner={} assignment={:?} charpoly_len={}",
                    s.partner, s.assignment, s.charpoly12.len()
                );
            }
        }
    }
    eprintln!("\nTOTAL survivors sobre las 4 clases E₉(4) = {total_survivors}");
    eprintln!("Tiempo = {elapsed:.2?}");
    if total_survivors == 0 {
        eprintln!(
            "VEREDICTO: 0 survivors ⇒ n=10 CERRADO sin Wei 2012 (apoyado sólo en E-F 1996,\n\
             Discrete Math. 160 (1996): clasificación completa de E₉(4) = {{R9, A, B, T}})."
        );
    } else {
        eprintln!(
            "HALLAZGO: {total_survivors} survivor(s) — NO es 0. Contradiría a Wei 2012;\n\
             requiere análisis (probable bug en la clase base correspondiente)."
        );
    }
    total_survivors == 0
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--n10") {
        return if run_n10() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        };
    }
    if args.iter().any(|a| a == "--r11") {
        let report = run_r11();
        return if report.skipped_by_count {
            eprintln!("FALLO R11: skipped_by_count (Σ a_c ≠ |K|−1 o a_c < 0)");
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        };
    }
    if !args.iter().any(|a| a == "--self-check") {
        eprintln!("uso: e12_descent --self-check | --r11 | --n10");
        eprintln!("  --self-check : análogo sintético s=3, n=5 (smoke)");
        eprintln!("  --r11        : descenso real sobre R11 ∈ E₁₁(5), target (1,13⁵)");
        eprintln!("  --n10        : ruta incondicional n=10 sobre E₉(4) (E-F 1996), target (1,11⁴)");
        return ExitCode::FAILURE;
    }
    let base = synthetic_base();
    let opts = DescentOpts {
        target_class_total: 3,
        seed: 1,
    };
    let report = descend(&base, &opts);
    println!("{}", descent_to_json(&report));
    // El análogo tiene ≥1 extensión (vuelta al 5-punto): smoke de sanidad.
    if report.survivors.is_empty() {
        eprintln!("FALLO self-check: el análogo debía producir ≥1 survivor");
        return ExitCode::FAILURE;
    }
    eprintln!(
        "self-check OK: {} survivor(s), {} asignaciones, {} podas CM4",
        report.survivors.len(),
        report.assignments_enumerated,
        report.pruned_cm4_closed
    );
    ExitCode::SUCCESS
}
