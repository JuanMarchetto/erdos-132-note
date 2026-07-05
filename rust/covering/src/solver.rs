//! Solver exacto de min|B| por branch-and-bound sobre vectores de valuación.
//!
//! Candidatos = elementos del intervalo con vector de valuaciones no nulo
//! (restringido a los primos de A, con cada componente saturada en el
//! objetivo: `min(v_p(m), target_p)` — saturar preserva la semántica de
//! cobertura y mejora las cotas).
//!
//! Poda por dominancia (forma SANA para cobertura con multiplicidades):
//! NO se eliminan candidatos dominados a priori — puede hacer falta usar
//! un elemento y su dominador a la vez (ej.: target v_2 = 3 con vectores
//! (1) y (2)). Lo sano: existe una solución óptima "cerrada por swaps"
//! en la que nunca se INCLUYE un elemento habiendo EXCLUIDO antes otro
//! que lo domina (si `v_j >= v_i` componente a componente, cambiar i por j
//! nunca empeora). Se poda esa rama.

use crate::instance::Instance;
use crate::valuation::valuations_in_interval;

/// Un cubrimiento B ⊆ I (elementos del intervalo, sin repetición).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cover {
    pub elements: Vec<u128>,
}

/// Candidato: elemento del intervalo + vector de valuaciones saturado.
#[derive(Debug, Clone)]
struct Cand {
    elem: u128,
    vals: Vec<u32>,
    total: u32,
}

/// ¿`a` domina (>= componente a componente) a `b`?
fn dominates(a: &[u32], b: &[u32]) -> bool {
    a.iter().zip(b).all(|(x, y)| x >= y)
}

/// Mínimo |B| exacto. `None` si la instancia es infactible
/// (el intervalo entero no reúne las valuaciones necesarias).
pub fn min_cover(inst: &Instance) -> Option<Cover> {
    min_cover_bounded(inst, usize::MAX)
}

/// Mínimo |B| exacto ENTRE los cubrimientos de tamaño `<= max_size`.
/// `None` si no existe cubrimiento de ese tamaño (sea porque la instancia
/// es infactible o porque `f > max_size`). Con `max_size = usize::MAX`
/// coincide con [`min_cover`].
///
/// La poda por dominancia sigue siendo válida con cota: el argumento de
/// intercambio no aumenta el tamaño de la solución.
pub fn min_cover_bounded(inst: &Instance, max_size: usize) -> Option<Cover> {
    let target_map = inst.target();
    let primes: Vec<u64> = target_map.keys().copied().collect();
    let target: Vec<u32> = target_map.values().copied().collect();
    let len = inst.interval_len();

    // Valuaciones de todo el intervalo, por primo, sin factorizar.
    let per_prime: Vec<Vec<u32>> = primes
        .iter()
        .map(|&p| valuations_in_interval(inst.start, len, p))
        .collect();

    let mut cands: Vec<Cand> = (0..len as usize)
        .filter_map(|i| {
            let vals: Vec<u32> = per_prime
                .iter()
                .zip(&target)
                .map(|(col, &t)| col[i].min(t))
                .collect();
            let total: u32 = vals.iter().sum();
            (total > 0).then(|| Cand {
                elem: inst.start + i as u128,
                vals,
                total,
            })
        })
        .collect();

    // Factibilidad global.
    for (k, &t) in target.iter().enumerate() {
        let avail: u32 = cands.iter().map(|c| c.vals[k]).sum();
        if avail < t {
            return None;
        }
    }

    // Orden: mayor aporte primero (mejor cota superior temprana).
    cands.sort_by(|a, b| b.total.cmp(&a.total).then(a.elem.cmp(&b.elem)));

    // Sumas de sufijo por primo, para poda de factibilidad del sufijo.
    let n = cands.len();
    let np = primes.len();
    let mut suffix = vec![vec![0u64; np]; n + 1];
    for i in (0..n).rev() {
        suffix[i] = suffix[i + 1]
            .iter()
            .zip(&cands[i].vals)
            .map(|(&s, &v)| s + u64::from(v))
            .collect();
    }

    let mut best: Option<Vec<usize>> = None;
    let mut remaining = target.clone();
    let mut chosen: Vec<usize> = Vec::new();
    let mut excluded: Vec<usize> = Vec::new();
    // Cota virtual inicial: solo se aceptan soluciones < cap.
    let cap = max_size.saturating_add(1);

    dfs(
        0,
        &cands,
        &suffix,
        &mut remaining,
        &mut chosen,
        &mut excluded,
        cap,
        &mut best,
    );

    best.map(|idxs| {
        let mut elements: Vec<u128> = idxs.iter().map(|&i| cands[i].elem).collect();
        elements.sort_unstable();
        Cover { elements }
    })
}

#[allow(clippy::too_many_arguments)]
fn dfs(
    idx: usize,
    cands: &[Cand],
    suffix: &[Vec<u64>],
    remaining: &mut Vec<u32>,
    chosen: &mut Vec<usize>,
    excluded: &mut Vec<usize>,
    cap: usize,
    best: &mut Option<Vec<usize>>,
) {
    if remaining.iter().all(|&r| r == 0) {
        if best.as_ref().is_none_or(|b| chosen.len() < b.len()) {
            *best = Some(chosen.clone());
        }
        return;
    }
    if idx == cands.len() {
        return;
    }
    let best_len = best.as_ref().map(|b| b.len()).unwrap_or(cap);

    // Poda: factibilidad del sufijo.
    for (k, &r) in remaining.iter().enumerate() {
        if suffix[idx][k] < u64::from(r) {
            return;
        }
    }
    // Cota inferior: para cada primo, ceil(restante / max aporte por elemento).
    let mut lb = 0usize;
    for (k, &r) in remaining.iter().enumerate() {
        if r == 0 {
            continue;
        }
        let maxv = cands[idx..].iter().map(|c| c.vals[k]).max().unwrap_or(0);
        if maxv == 0 {
            return; // hay demanda pero nadie aporta
        }
        lb = lb.max(r.div_ceil(maxv) as usize);
    }
    if chosen.len() + lb >= best_len {
        return;
    }

    // Rama INCLUIR (salvo poda por dominancia contra excluidos previos).
    let cur = &cands[idx];
    let blocked = excluded
        .iter()
        .any(|&j| dominates(&cands[j].vals, &cur.vals));
    if !blocked {
        let saved = remaining.clone();
        for (k, r) in remaining.iter_mut().enumerate() {
            *r = r.saturating_sub(cur.vals[k]);
        }
        chosen.push(idx);
        dfs(
            idx + 1,
            cands,
            suffix,
            remaining,
            chosen,
            excluded,
            cap,
            best,
        );
        chosen.pop();
        *remaining = saved;
    }

    // Rama EXCLUIR.
    excluded.push(idx);
    dfs(
        idx + 1,
        cands,
        suffix,
        remaining,
        chosen,
        excluded,
        cap,
        best,
    );
    excluded.pop();
}

/// Fuerza bruta sobre todos los subconjuntos del intervalo
/// (solo para tests; requiere `max(A) <= 25`).
pub fn brute_force_min_cover(inst: &Instance) -> Option<usize> {
    let len = inst.interval_len();
    assert!(len <= 25, "fuerza bruta solo para intervalos chicos");
    let elems: Vec<u128> = (0..len).map(|i| inst.start + u128::from(i)).collect();
    let mut best: Option<usize> = None;
    for mask in 0u32..(1 << len) {
        let size = mask.count_ones() as usize;
        if best.is_some_and(|b| size >= b) {
            continue;
        }
        let subset: Vec<u128> = elems
            .iter()
            .enumerate()
            .filter(|(i, _)| mask >> i & 1 == 1)
            .map(|(_, &e)| e)
            .collect();
        if inst.covers(&subset) {
            best = Some(size);
        }
    }
    best
}
