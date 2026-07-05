//! Verificación EXACTA por hoja (diseño `phase-c-design.md` §2.6 items
//! 1(iii)/1(iv)/2; contrato paso 3 §4). Toma los candidatos numéricos de
//! [`super::solve`] (guía NO vinculante) y decide EXACTAMENTE, sobre un
//! cuerpo de números `Q(α)` ([`crate::algnum`]), si son soluciones reales
//! del sistema de Cayley–Menger de la hoja:
//!
//! - **(a) verificación exacta:** cada candidato se levanta a un ÚNICO
//!   cuerpo `K = Q(α)` (α = la coordenada de mayor grado del candidato; el
//!   resto se despeja EXACTO por gcd de las ecuaciones sobre `K`) y se
//!   evalúan TODAS las `CM₄ = 0` (`cm.rs`) en `y(α)`: deben dar `0` exacto
//!   en `K` (cero flotantes; [`crate::algnum::NumberField`]).
//! - **(b) completitud independiente:** por eliminación (`elim`) se calcula
//!   la resultante `R(y) ≠ 0`, se aíslan sus raíces reales
//!   ([`crate::algnum::sturm_isolate`]) y se LEVANTA cada raíz
//!   ([`crate::elim::real_fiber`], exacto) para obtener TODAS las
//!   soluciones reales del sistema — independiente del camino de solve. Si
//!   toda raíz se levantó dentro del presupuesto ⇒ la lista es completa y
//!   el veredicto de la hoja es firme; si alguna excede el presupuesto ⇒
//!   `complete = false` (conservador, nunca declara completo de más). El
//!   veredicto `Infeasible` exige `complete` (contrato §4.3).
//! - **(c) filtro exacto:** soluciones reales, `y_j > 0` y distintas dos a
//!   dos (`sign`/`cmp` exactos, [`crate::algnum`]).
//! - **(d) sombras:** una solución con dos coordenadas IGUALES (menos de
//!   `s` distancias distintas) se descarta con certificado de igualdad
//!   exacta (`cmp == Equal`, es decir `sign(y_a − y_b) = 0`).
//!
//! Devuelve por hoja la lista de soluciones exactas válidas + los
//! certificados de descarte (sombra / no positiva / espuria).
//!
//! Sin flotantes en ningún camino de decisión: los veredictos salen de la
//! aritmética exacta de `Q(α)` (BigRational/IntPoly/Sturm).

#![allow(dead_code)]

use crate::algnum::{sturm_isolate, AlgNum, IntPoly, NumberField, RealRoot};
use crate::cm::{cm_system_with, CmStrength, Poly as CmPoly};
use crate::colorgraph::Coloring;
use crate::dyadic::Dyadic;
use crate::elim::{dehomogenize, solve_system, AlgPoint, ElimOpts, LiftBudget, MPoly};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

// ─────────────────────────── tipos públicos ───────────────────────────

/// Opciones de verificación (guía de eliminación; ningún veredicto de
/// (a),(c),(d) depende de ellas — sólo la completitud (b) usa la
/// eliminación).
#[derive(Debug, Clone)]
pub struct VerifyOpts {
    pub max_retries: u32,
    pub seed: u64,
    pub max_field_degree: usize,
}

impl Default for VerifyOpts {
    fn default() -> Self {
        VerifyOpts {
            max_retries: 8,
            seed: 1,
            max_field_degree: 64,
        }
    }
}

/// Solución exacta de la hoja sobre un cuerpo `K = Q(α)`: vector `y` de
/// largo `s_used` con `y[0] = 1` (deshomogeneización `y₀ := 1`), más los
/// veredictos exactos de filtro. `accepted = eqs_ok ∧ positive ∧ distinct`.
#[derive(Debug, Clone)]
pub struct VerifiedSolution {
    pub field: NumberField,
    pub y: Vec<AlgNum>,
    pub eqs_ok: bool,
    pub positive: bool,
    pub distinct: bool,
    pub accepted: bool,
}

/// Motivo de descarte de un candidato, con evidencia exacta.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiscardReason {
    /// `sign(y_color) ≤ 0` (coordenada no positiva).
    NonPositive { color: usize, sign: i32 },
    /// `y_a = y_b` exacto (sombra: menos de `s` distancias distintas).
    Shadow { color_a: usize, color_b: usize },
    /// El candidato NO satisface alguna `CM₄ = 0` en `K` (raíz espuria del
    /// subsistema / minpoly adivinado incorrecto).
    EqsFail,
    /// No se pudo construir el cuerpo exacto del candidato (minpoly
    /// ausente, o coordenada no despejable sobre `K`): queda indeterminado.
    Undetermined,
}

/// Certificado de descarte: motivo + minpoly del generador usado (auditoría).
#[derive(Debug, Clone)]
pub struct DiscardCert {
    pub reason: DiscardReason,
    pub gen_minpoly: IntPoly,
}

/// Veredicto de la hoja (contrato §4.3, versión de este módulo).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyVerdict {
    Realizable,
    Infeasible,
    Undecided,
}

/// Resultado de la verificación de una hoja.
#[derive(Debug, Clone)]
pub struct LeafVerification {
    pub verdict: VerifyVerdict,
    pub complete: bool,
    pub solutions: Vec<VerifiedSolution>,
    pub discards: Vec<DiscardCert>,
}

// ─────────────────────── polinomios sobre Q(α) ────────────────────────

/// Quita coeficientes líderes nulos (por `field.is_zero`, exacto).
fn an_trim(k: &NumberField, c: &mut Vec<AlgNum>) {
    while c.last().is_some_and(|a| k.is_zero(a)) {
        c.pop();
    }
}

/// Resto de la división `a mod b` en `K[x]` (coeficientes `AlgNum`, líder
/// de `b` invertido con `field.inv`). `Err(())` si `b` es nulo o su líder
/// no es invertible (minpoly de `K` reducible: divisor de cero).
#[allow(clippy::result_unit_err)]
fn an_rem(k: &NumberField, a: &[AlgNum], b: &[AlgNum]) -> Result<Vec<AlgNum>, ()> {
    let mut r = a.to_vec();
    an_trim(k, &mut r);
    let mut bb = b.to_vec();
    an_trim(k, &mut bb);
    if bb.is_empty() {
        return Err(());
    }
    let bdeg = bb.len() - 1;
    let lc_inv = k.inv(&bb[bdeg]).map_err(|_| ())?;
    while r.len() > bdeg {
        let rdeg = r.len() - 1;
        let shift = rdeg - bdeg;
        let coef = k.mul(&r[rdeg], &lc_inv);
        for (j, bc) in bb.iter().enumerate() {
            let sub = k.mul(&coef, bc);
            r[shift + j] = k.sub(&r[shift + j], &sub);
        }
        // el término líder de r se cancela EXACTO ⇒ `an_trim` reduce el
        // grado en ≥ 1 por iteración (terminación garantizada).
        let before = r.len();
        an_trim(k, &mut r);
        debug_assert!(r.len() < before, "an_rem: el resto no decreció");
    }
    Ok(r)
}

/// GCD por división en `K[x]` (Euclides exacto). Vacío si ambos nulos.
#[allow(clippy::result_unit_err)]
fn an_gcd(k: &NumberField, a: &[AlgNum], b: &[AlgNum]) -> Result<Vec<AlgNum>, ()> {
    let mut x = a.to_vec();
    an_trim(k, &mut x);
    let mut y = b.to_vec();
    an_trim(k, &mut y);
    while !y.is_empty() {
        let r = an_rem(k, &x, &y)?;
        x = y;
        y = r;
    }
    Ok(x)
}

/// Coeficientes (ascendentes, en `K`) de `q` visto como univariado en la
/// variable `u`, sustituyendo las variables ya conocidas. `None` si aparece
/// una incógnita todavía no fijada.
fn poly_in_var(
    k: &NumberField,
    q: &MPoly,
    u: usize,
    known: &[Option<AlgNum>],
) -> Option<Vec<AlgNum>> {
    let d = q.deg_var(u);
    let mut coeffs = vec![k.from_rational(BigRational::zero()); d + 1];
    for t in &q.terms {
        let mut val = k.from_rational(BigRational::from(t.coef.clone()));
        for (v, &e) in t.exps.iter().enumerate() {
            if v == u || e == 0 {
                continue;
            }
            match known.get(v).and_then(|o| o.as_ref()) {
                Some(a) => val = k.mul(&val, &k.pow(a, e as u64)),
                None => return None,
            }
        }
        let idx = t.exps[u] as usize;
        coeffs[idx] = k.add(&coeffs[idx], &val);
    }
    Some(coeffs)
}

/// Evalúa un `cm::Poly` homogéneo (variables `y_0..y_{s−1}`) en `vals`
/// sobre `K` (aritmética exacta de cuerpo).
fn eval_cm_on_field(k: &NumberField, p: &CmPoly, vals: &[AlgNum]) -> AlgNum {
    let mut acc = k.from_rational(BigRational::zero());
    for t in &p.terms {
        let mut val = k.from_rational(BigRational::from(BigInt::from(t.coef)));
        for (v, &e) in t.exps.iter().enumerate() {
            if e > 0 {
                val = k.mul(&val, &k.pow(&vals[v], e as u64));
            }
        }
        acc = k.add(&acc, &val);
    }
    acc
}

// ─────────────────────── utilidades diádicas ──────────────────────────

/// Valor racional exacto de un diádico `m·2^e`.
fn dyadic_to_rational(d: &Dyadic) -> BigRational {
    let m = d.mantissa().clone();
    let e = d.exp();
    if e >= 0 {
        BigRational::from(m * (BigInt::one() << e as usize))
    } else {
        BigRational::new(m, BigInt::one() << (-e) as usize)
    }
}

/// Elige la raíz real de `sf` (squarefree) más cercana a la aproximación
/// diádica `approx`: refina cada raíz y devuelve la que contiene a `approx`
/// o, en su defecto, la de punto medio más cercano. La elección es sólo
/// GUÍA — la verificación exacta posterior descarta un match errado —, así
/// que basta con el más cercano (sound: un pick malo ⇒ `EqsFail`, no
/// veredicto falso). `None` si `sf` no tiene raíces reales.
fn root_at(sf: &IntPoly, approx: &Dyadic) -> Option<RealRoot> {
    let ar = dyadic_to_rational(approx);
    let roots = sturm_isolate(sf);
    let mut best: Option<(BigRational, RealRoot)> = None;
    for mut r in roots {
        r.refine(48);
        let lo = dyadic_to_rational(r.interval.lo());
        let hi = dyadic_to_rational(r.interval.hi());
        if lo <= ar && ar <= hi {
            return Some(r);
        }
        let mid = (&lo + &hi) / BigRational::from(BigInt::from(2));
        let dist = (&mid - &ar).abs();
        match &best {
            Some((d, _)) if *d <= dist => {}
            _ => best = Some((dist, r)),
        }
    }
    best.map(|(_, r)| r)
}

// ─────────────────────── construcción del cuerpo ──────────────────────

/// Raíz racional de un minpoly de grado 1 `a₁·t + a₀`: `−a₀/a₁`.
fn rational_root_deg1(p: &IntPoly) -> Option<BigRational> {
    if p.degree() != 1 {
        return None;
    }
    let a0 = p.coeffs[0].clone();
    let a1 = p.coeffs[1].clone();
    Some(-BigRational::new(a0, a1))
}

/// Levanta un candidato a un ÚNICO cuerpo `K = Q(α)`: α = la coordenada
/// (color `1..s_used`) de mayor grado de minpoly; el resto se despeja
/// EXACTO por gcd de las ecuaciones deshomogeneizadas sobre `K`. Devuelve
/// `(K, y)` con `y[0] = 1` (deshomogeneización) y `len == s_used`, o `None`
/// si no se pudo determinar (minpoly generador ausente, o alguna
/// coordenada no despejable sobre `K`).
fn build_field(g: &Coloring, cand: &super::LeafCandidate) -> Option<(NumberField, Vec<AlgNum>)> {
    let s_used = g.num_colors();
    if cand.coords.len() != s_used {
        return None;
    }
    if s_used == 1 {
        let k = NumberField::rationals();
        let one = k.from_rational(BigRational::one());
        return Some((k, vec![one]));
    }
    // Generador = color 1..s_used de minpoly de mayor grado (empate: menor
    // índice). Debe tener minpoly presente.
    let mut gi = 0usize;
    let mut gdeg = 0usize;
    for c in 1..s_used {
        if let Some(mp) = &cand.coords[c].minpoly {
            let d = mp.degree();
            if d > gdeg {
                gdeg = d;
                gi = c;
            }
        }
    }
    if gi == 0 {
        return None;
    }
    let gen_mp = cand.coords[gi].minpoly.as_ref()?.squarefree_part();
    let root = root_at(&gen_mp, &cand.coords[gi].approx)?;
    let k = NumberField::new(root.poly.clone(), root.interval.clone()).ok()?;

    let nvars = s_used - 1;
    let mut yvar: Vec<Option<AlgNum>> = vec![None; nvars];
    // generador y coordenadas racionales conocidas de una.
    yvar[gi - 1] = Some(k.gen());
    for c in 1..s_used {
        if c == gi || yvar[c - 1].is_some() {
            continue;
        }
        if let Some(mp) = &cand.coords[c].minpoly {
            if let Some(r) = rational_root_deg1(mp) {
                yvar[c - 1] = Some(k.from_rational(r));
            }
        }
    }

    // Despeje EXACTO del resto por gcd de las ecuaciones sobre K.
    let sys = cm_system_with(g, CmStrength::Cm4);
    let eqs: Vec<MPoly> = sys
        .eqs
        .iter()
        .map(|p| dehomogenize(p, s_used))
        .filter(|p| !p.terms.is_empty())
        .collect();
    loop {
        if yvar.iter().all(|o| o.is_some()) {
            break;
        }
        let mut progress = false;
        for u in 0..nvars {
            if yvar[u].is_some() {
                continue;
            }
            let mut acc: Option<Vec<AlgNum>> = None;
            for q in &eqs {
                let coeffs = match poly_in_var(&k, q, u, &yvar) {
                    Some(c) => c,
                    None => continue,
                };
                let mut cc = coeffs;
                an_trim(&k, &mut cc);
                if cc.len() <= 1 {
                    continue; // sin información sobre u
                }
                acc = Some(match acc {
                    None => cc,
                    Some(prev) => an_gcd(&k, &prev, &cc).ok()?,
                });
            }
            if let Some(mut gc) = acc {
                an_trim(&k, &mut gc);
                if gc.len() == 2 {
                    let inv = k.inv(&gc[1]).ok()?;
                    let val = k.mul(&k.neg(&gc[0]), &inv);
                    yvar[u] = Some(val);
                    progress = true;
                }
            }
        }
        if !progress {
            return None;
        }
    }

    let mut y = Vec::with_capacity(s_used);
    y.push(k.from_rational(BigRational::one()));
    for o in yvar {
        y.push(o.expect("todas determinadas al salir del loop"));
    }
    Some((k, y))
}

// ─────────────────────────── filtro exacto ────────────────────────────

/// Aplica el filtro exacto (a)/(c)/(d) a un `y` sobre `K`: `CM₄ = 0`
/// exacto (a), positividad y distinción dos a dos (c)/(d).
fn classify(k: &NumberField, g: &Coloring, y: &[AlgNum]) -> VerifiedSolution {
    let positive = y.iter().all(|yj| k.sign(yj) > 0);
    let distinct = shadow_pair(k, y).is_none();
    let sys = cm_system_with(g, CmStrength::Cm4);
    let eqs_ok = sys
        .eqs
        .iter()
        .all(|p| k.is_zero(&eval_cm_on_field(k, p, y)));
    let accepted = eqs_ok && positive && distinct;
    VerifiedSolution {
        field: k.clone(),
        y: y.to_vec(),
        eqs_ok,
        positive,
        distinct,
        accepted,
    }
}

/// Primer par de coordenadas IGUALES (sombra: `sign(y_a − y_b) = 0`), o
/// `None` si todas distintas dos a dos.
fn shadow_pair(k: &NumberField, y: &[AlgNum]) -> Option<(usize, usize)> {
    for i in 0..y.len() {
        for j in (i + 1)..y.len() {
            if k.cmp(&y[i], &y[j]) == std::cmp::Ordering::Equal {
                return Some((i, j));
            }
        }
    }
    None
}

// ─────────────────────────── API pública ──────────────────────────────

/// Verifica un candidato de [`super::solve`] EXACTAMENTE (items (a),(c),(d)).
/// `Ok(sol)` si se pudo construir el cuerpo exacto y las `CM₄` se
/// evaluaron (revisá `sol.accepted`/`positive`/`distinct`); `Err(reason)`
/// si el candidato es espurio (no satisface las ecuaciones) o indeterminado.
pub fn verify_candidate(
    g: &Coloring,
    cand: &super::LeafCandidate,
    _opts: &VerifyOpts,
) -> Result<VerifiedSolution, DiscardReason> {
    let (k, y) = build_field(g, cand).ok_or(DiscardReason::Undetermined)?;
    let sol = classify(&k, g, &y);
    if !sol.eqs_ok {
        // Candidato espurio: el minpoly adivinado o la raíz elegida NO son
        // una solución real del sistema (las `CM₄` no se anulan exacto).
        return Err(DiscardReason::EqsFail);
    }
    Ok(sol)
}

/// ¿Dos soluciones son la misma clase? (coordenadas iguales dos a dos,
/// comparación exacta en el cuerpo de la primera). Sólo compara cuando
/// ambas viven en un cuerpo del mismo grado (heurística de deduplicación;
/// no afecta soundness — sólo evita duplicar la MISMA solución).
fn same_solution(a: &VerifiedSolution, b: &VerifiedSolution) -> bool {
    if a.field.degree() != b.field.degree() || a.y.len() != b.y.len() {
        return false;
    }
    // Compara por envoltura diádica refinada de cada coordenada.
    a.y.iter().zip(b.y.iter()).all(|(x, z)| {
        let ix = a.field.enclose(x, 96);
        let iz = b.field.enclose(z, 96);
        // solapan y ambos anchos ínfimos ⇒ mismo valor (heurística).
        dyadic_to_rational(ix.lo()) <= dyadic_to_rational(iz.hi())
            && dyadic_to_rational(iz.lo()) <= dyadic_to_rational(ix.hi())
    })
}

/// Levanta un punto algebraico de la fibra real (coords deshomogeneizadas,
/// `coords[c−1]` = color `c`, color 0 = 1) a una [`VerifiedSolution`]
/// EXACTA sobre su propio cuerpo `Q(γ)` — sin depender del camino de
/// `solve` (esta ES la solución load-bearing de la eliminación, diseño
/// §2.6-1(iv), contrato §4.1 pasos 5-6). Aplica el mismo filtro exacto
/// (a)/(c)/(d) que a los candidatos adivinados.
fn algpoint_solution(g: &Coloring, p: &AlgPoint) -> VerifiedSolution {
    let k = &p.field;
    let mut y = Vec::with_capacity(p.coords.len() + 1);
    y.push(k.from_rational(BigRational::one()));
    y.extend(p.coords.iter().cloned());
    classify(k, g, &y)
}

/// Conjunto COMPLETO de puntos reales del sistema por eliminación
/// (`elim`): resultante `R`, raíces reales aisladas y levantado exacto por
/// `real_fiber`. `None` si la eliminación falla o alguna raíz excede el
/// presupuesto de levantado (⇒ completitud NO garantizada). `Some(pts)`
/// (posiblemente vacío) ⇒ `pts` cubre TODAS las soluciones reales del
/// sistema (item (b), sound).
fn elim_solutions(g: &Coloring, opts: &VerifyOpts) -> Option<Vec<AlgPoint>> {
    let s_used = g.num_colors();
    if s_used < 2 {
        return Some(Vec::new());
    }
    let nvars = s_used - 1;
    let sys = cm_system_with(g, CmStrength::Cm4);
    let eqs: Vec<MPoly> = sys
        .eqs
        .iter()
        .map(|p| dehomogenize(p, s_used))
        .filter(|p| !p.terms.is_empty())
        .collect();
    if eqs.len() < nvars {
        return None;
    }
    let elim_opts = ElimOpts {
        max_retries: opts.max_retries,
        seed: opts.seed,
    };
    let budget = LiftBudget {
        max_field_degree: opts.max_field_degree,
        max_candidates: 4096,
    };
    // Censo COMPLETO robusto a proyecciones no separantes (elim §2.6-1(iv)):
    // `solve_system` reintenta cambios de coordenadas hasta levantar TODAS
    // las fibras (posición de shape) y construye el cuerpo GENUINO de cada
    // raíz (evita `Q[t]/(rsf)` con `rsf` reducible — causa raíz del gap V3).
    // `Err` ⇒ ninguna proyección del presupuesto separó ⇒ censo incompleto
    // ⇒ conservador (`None`; nunca declara `Infeasible` de más).
    solve_system(&eqs, nvars, &elim_opts, &budget).ok()
}

pub fn verify_leaf(
    g: &Coloring,
    cands: &[super::LeafCandidate],
    opts: &VerifyOpts,
) -> LeafVerification {
    let mut solutions: Vec<VerifiedSolution> = Vec::new();
    let mut discards: Vec<DiscardCert> = Vec::new();
    for cand in cands {
        match verify_candidate(g, cand, opts) {
            Ok(sol) => {
                if sol.accepted {
                    if !solutions.iter().any(|s| same_solution(&sol, s)) {
                        solutions.push(sol);
                    }
                } else if !sol.distinct {
                    let (a, b) = shadow_pair(&sol.field, &sol.y)
                        .expect("distinct=false ⇒ hay par sombra");
                    discards.push(DiscardCert {
                        reason: DiscardReason::Shadow {
                            color_a: a,
                            color_b: b,
                        },
                        gen_minpoly: sol.field.minpoly().clone(),
                    });
                } else if !sol.positive {
                    let color = sol
                        .y
                        .iter()
                        .position(|yj| sol.field.sign(yj) <= 0)
                        .expect("positive=false ⇒ hay coord ≤ 0");
                    let s = sol.field.sign(&sol.y[color]);
                    discards.push(DiscardCert {
                        reason: DiscardReason::NonPositive { color, sign: s },
                        gen_minpoly: sol.field.minpoly().clone(),
                    });
                }
            }
            Err(reason) => discards.push(DiscardCert {
                reason,
                gen_minpoly: IntPoly::zero(),
            }),
        }
    }

    // Censo load-bearing por eliminación (item (b), diseño §2.6-1(iv),
    // contrato §4.1 pasos 4-6): `real_fiber` da TODAS las soluciones
    // reales del sistema, independiente de `solve`. Cada punto VÁLIDO se
    // levanta a `VerifiedSolution` y se incorpora al censo (deduplicado
    // contra los candidatos adivinados) — NO se reduce a un booleano: una
    // clase que la eliminación halló y el adivinado erró DEBE quedar
    // listada, no desaparecer sin marca.
    let elim = elim_solutions(g, opts);
    let complete = elim.is_some();
    if let Some(pts) = &elim {
        for p in pts {
            let sol = algpoint_solution(g, p);
            if sol.accepted && !solutions.iter().any(|s| same_solution(&sol, s)) {
                solutions.push(sol);
            }
        }
    }

    let verdict = if !solutions.is_empty() {
        VerifyVerdict::Realizable
    } else if complete {
        VerifyVerdict::Infeasible
    } else {
        VerifyVerdict::Undecided
    };

    LeafVerification {
        verdict,
        complete,
        solutions,
        discards,
    }
}
