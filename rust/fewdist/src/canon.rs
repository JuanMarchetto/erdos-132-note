//! Canonicidad lex-min bajo `Sₙ × S_s`.
//!
//! Un coloring es canónico si su vec es lex-mínimo sobre todas las
//! permutaciones de vértices, con los colores renombrados por primera
//! aparición a lo largo del vec (esto implementa el cociente por `S_s`
//! sin enumerar `s!` relabelings — diseño §2.3).
//!
//! Implementación de REFERENCIA por fuerza bruta (`n!` permutaciones,
//! algoritmo de Heap, abort temprano), validada contra S–Ö Table 3.
//! El backtracking con invariantes ("mini-nauty", necesario para
//! n = 10..11) es del paso 2 y se testeará exhaustivamente contra esta
//! para n ≤ 7 (plan de verificación V1).

use crate::colorgraph::{eidx, Coloring, MAX_S};

/// ¿El vec permutado-y-recoloreado es `>=` (lex) que `v`?
/// Devuelve `false` sii es estrictamente menor (testigo de no canonicidad).
#[inline]
fn permuted_not_smaller(v: &[u8], n: usize, perm: &[usize]) -> bool {
    let mut relabel = [u8::MAX; MAX_S];
    let mut next: u8 = 0;
    let mut pos = 0usize;
    for a in 1..n {
        for b in 0..a {
            let (pa, pb) = (perm[a], perm[b]);
            let old = v[if pa > pb { eidx(pa, pb) } else { eidx(pb, pa) }];
            let r = &mut relabel[old as usize];
            if *r == u8::MAX {
                *r = next;
                next += 1;
            }
            let cnew = *r;
            let corig = v[pos];
            if cnew < corig {
                return false;
            }
            if cnew > corig {
                return true;
            }
            pos += 1;
        }
    }
    true
}

/// Vec permutado y recoloreado por primera aparición, completo.
fn permuted_vec(v: &[u8], n: usize, perm: &[usize], out: &mut [u8]) {
    let mut relabel = [u8::MAX; MAX_S];
    let mut next: u8 = 0;
    let mut pos = 0usize;
    for a in 1..n {
        for b in 0..a {
            let (pa, pb) = (perm[a], perm[b]);
            let old = v[if pa > pb { eidx(pa, pb) } else { eidx(pb, pa) }];
            let r = &mut relabel[old as usize];
            if *r == u8::MAX {
                *r = next;
                next += 1;
            }
            out[pos] = *r;
            pos += 1;
        }
    }
}

/// Recorre las `n!` permutaciones con el algoritmo de Heap; corta apenas
/// `visit` devuelve `false`.
fn heap_permutations(n: usize, mut visit: impl FnMut(&[usize]) -> bool) -> bool {
    let mut perm: Vec<usize> = (0..n).collect();
    let mut c = vec![0usize; n];
    if !visit(&perm) {
        return false;
    }
    let mut i = 0;
    while i < n {
        if c[i] < i {
            if i % 2 == 0 {
                perm.swap(0, i);
            } else {
                perm.swap(c[i], i);
            }
            if !visit(&perm) {
                return false;
            }
            c[i] += 1;
            i = 0;
        } else {
            c[i] = 0;
            i += 1;
        }
    }
    true
}

/// Test de canonicidad (fuerza bruta con abort temprano).
pub fn is_canonical(g: &Coloring) -> bool {
    let (v, n) = (g.vec(), g.n());
    heap_permutations(n, |perm| permuted_not_smaller(v, n, perm))
}

/// Forma canónica: mínimo lex de `{vec(σ(g)) : σ ∈ Sₙ}` con recoloreo
/// por primera aparición (fuerza bruta; para configs conocidas n ≤ 9).
pub fn canonical_form(g: &Coloring) -> Coloring {
    let (v, n) = (g.vec(), g.n());
    let m = v.len();
    let mut best: Option<Vec<u8>> = None;
    let mut buf = vec![0u8; m];
    heap_permutations(n, |perm| {
        permuted_vec(v, n, perm, &mut buf);
        match &best {
            Some(b) if buf.as_slice() >= b.as_slice() => {}
            _ => best = Some(buf.clone()),
        }
        true
    });
    Coloring::from_vec(n, best.expect("n >= 2 siempre visita permutaciones"))
}

// ---------------------------------------------------------------------
// "mini-nauty" (diseño §2.3): backtracking sobre órdenes parciales de
// vértices con poda lex — la implementación EFICIENTE, para que
// n = 10–11 sea tratable. Misma forma canónica que la fuerza bruta
// (definición idéntica: lex-min bajo `Sₙ × S_s` con recoloreo por
// primera aparición); la fuerza bruta queda como oráculo de regresión
// (V1, `tests/canon_fast_tests.rs`).
//
// Idea: construir la permutación posición por posición. Al ubicar el
// vértice de la posición `k` se emite su fila (colores hacia las
// posiciones `0..k`, recoloreados por primera aparición con el mapa
// parcial). La comparación lex contra la referencia poda apenas una
// entrada difiere: solo se exploran prefijos que EMPATAN — el árbol de
// empates es órdenes de magnitud menor que `n!`.
//
// NOTA de soundness: NO hay poda por invariantes de vértice — una poda
// así no es correcta para lex-min (la permutación minimizante puede
// empezar en cualquier vértice); la poda lex por prefijos es exacta
// por definición. La forma canónica se obtiene por mejora iterada:
// `best := greedy`; mientras exista una permutación con vec < best
// (búsqueda de empates + completado), reemplazar. Cada paso decrece
// estrictamente en lex ⇒ termina en el mínimo.
// ---------------------------------------------------------------------

use crate::colorgraph::MAX_N;

/// Matriz de colores n×n (acceso O(1) en el backtracking).
struct ColorMat {
    n: usize,
    m: [[u8; MAX_N]; MAX_N],
}

impl ColorMat {
    fn new(g: &Coloring) -> ColorMat {
        let n = g.n();
        let mut m = [[0u8; MAX_N]; MAX_N];
        #[allow(clippy::needless_range_loop)]
        for i in 1..n {
            for j in 0..i {
                let c = g.vec()[eidx(i, j)];
                m[i][j] = c;
                m[j][i] = c;
            }
        }
        ColorMat { n, m }
    }
}

/// Estado del DFS: orden parcial + mapa de recoloreo por primera
/// aparición. `relabel`/`next_color` se salvan/restauran POR VALOR en
/// cada frame (son 9 bytes: no hace falta lógica de deshacer).
struct FastState<'a> {
    cm: &'a ColorMat,
    pos: [usize; MAX_N],
    used: u16,
    relabel: [u8; MAX_S],
    next_color: u8,
}

impl FastState<'_> {
    /// Emite la fila de la posición `k` para el candidato `u`
    /// comparando entrada a entrada contra `refv[base..base+k]`,
    /// extendiendo el mapa de colores. Corta en la primera diferencia.
    fn row_cmp(&mut self, k: usize, u: usize, refv: &[u8], base: usize) -> std::cmp::Ordering {
        for t in 0..k {
            let old = self.cm.m[u][self.pos[t]] as usize;
            if self.relabel[old] == u8::MAX {
                self.relabel[old] = self.next_color;
                self.next_color += 1;
            }
            let cnew = self.relabel[old];
            let cref = refv[base + t];
            if cnew != cref {
                return cnew.cmp(&cref);
            }
        }
        std::cmp::Ordering::Equal
    }

    /// Completa la permutación parcial (posiciones `k..n`) con los
    /// vértices restantes en orden ascendente y devuelve el vec
    /// completo relabelado de la permutación resultante.
    fn complete_vec(&mut self, k: usize, prefix: &[u8]) -> Vec<u8> {
        let n = self.cm.n;
        let mut out = Vec::with_capacity(n * (n - 1) / 2);
        out.extend_from_slice(prefix);
        let mut kk = k;
        for u in 0..n {
            if self.used & (1 << u) != 0 {
                continue;
            }
            for t in 0..kk {
                let old = self.cm.m[u][self.pos[t]] as usize;
                if self.relabel[old] == u8::MAX {
                    self.relabel[old] = self.next_color;
                    self.next_color += 1;
                }
                out.push(self.relabel[old]);
            }
            self.pos[kk] = u;
            self.used |= 1 << u;
            kk += 1;
        }
        out
    }
}

/// DFS sobre el árbol de empates: ¿existe σ con vec relabelado < refv?
/// Si `witness` es `Some`, al encontrarlo deposita el vec completo (la
/// fila menor + completado ascendente — estrictamente < refv).
fn finds_smaller(
    st: &mut FastState,
    k: usize,
    base: usize,
    refv: &[u8],
    witness: &mut Option<Vec<u8>>,
) -> bool {
    let n = st.cm.n;
    if k == n {
        return false; // empate total (automorfismo): no es menor
    }
    for u in 0..n {
        if st.used & (1 << u) != 0 {
            continue;
        }
        let saved_relabel = st.relabel;
        let saved_next = st.next_color;
        match st.row_cmp(k, u, refv, base) {
            std::cmp::Ordering::Less => {
                if witness.is_some() {
                    // re-emitir la fila completa de u (row_cmp corta en
                    // la primera diferencia; acá se completa el mapa)
                    st.relabel = saved_relabel;
                    st.next_color = saved_next;
                    let mut prefix = refv[..base].to_vec();
                    for t in 0..k {
                        let old = st.cm.m[u][st.pos[t]] as usize;
                        if st.relabel[old] == u8::MAX {
                            st.relabel[old] = st.next_color;
                            st.next_color += 1;
                        }
                        prefix.push(st.relabel[old]);
                    }
                    st.pos[k] = u;
                    st.used |= 1 << u;
                    let full = st.complete_vec(k + 1, &prefix);
                    debug_assert!(full.as_slice() < refv);
                    *witness = Some(full);
                }
                return true;
            }
            std::cmp::Ordering::Equal => {
                st.pos[k] = u;
                st.used |= 1 << u;
                if finds_smaller(st, k + 1, base + k, refv, witness) {
                    return true;
                }
                st.used &= !(1 << u);
                st.relabel = saved_relabel;
                st.next_color = saved_next;
            }
            std::cmp::Ordering::Greater => {
                st.relabel = saved_relabel;
                st.next_color = saved_next;
            }
        }
    }
    false
}

fn fresh_state(cm: &ColorMat) -> FastState<'_> {
    FastState {
        cm,
        pos: [0; MAX_N],
        used: 0,
        relabel: [u8::MAX; MAX_S],
        next_color: 0,
    }
}

/// Test de canonicidad eficiente. Equivalente a [`is_canonical`]
/// (regresión exhaustiva/muestreada en `tests/canon_fast_tests.rs`).
pub fn is_canonical_fast(g: &Coloring) -> bool {
    let cm = ColorMat::new(g);
    let mut st = fresh_state(&cm);
    !finds_smaller(&mut st, 0, 0, g.vec(), &mut None)
}

/// Descenso greedy: en cada posición el candidato de fila lex-min
/// (empate: menor índice). Cota superior inicial correcta (es el vec de
/// una permutación válida; no necesariamente el mínimo).
fn greedy_form(cm: &ColorMat) -> Vec<u8> {
    let n = cm.n;
    let mut st = fresh_state(cm);
    let mut out: Vec<u8> = Vec::with_capacity(n * (n - 1) / 2);
    for k in 0..n {
        let mut best_u = usize::MAX;
        let mut best_row: Vec<u8> = Vec::new();
        for u in 0..n {
            if st.used & (1 << u) != 0 {
                continue;
            }
            let saved_relabel = st.relabel;
            let saved_next = st.next_color;
            let mut row = Vec::with_capacity(k);
            for t in 0..k {
                let old = st.cm.m[u][st.pos[t]] as usize;
                if st.relabel[old] == u8::MAX {
                    st.relabel[old] = st.next_color;
                    st.next_color += 1;
                }
                row.push(st.relabel[old]);
            }
            st.relabel = saved_relabel;
            st.next_color = saved_next;
            if best_u == usize::MAX || row < best_row {
                best_u = u;
                best_row = row;
            }
        }
        for t in 0..k {
            let old = st.cm.m[best_u][st.pos[t]] as usize;
            if st.relabel[old] == u8::MAX {
                st.relabel[old] = st.next_color;
                st.next_color += 1;
            }
        }
        st.pos[k] = best_u;
        st.used |= 1 << best_u;
        out.extend_from_slice(&best_row);
    }
    out
}

/// Forma canónica eficiente (misma definición que [`canonical_form`]):
/// mejora iterada — `best := greedy`; mientras el DFS de empates
/// encuentre un vec < best, reemplazar. Decrece estrictamente en lex
/// sobre un conjunto finito ⇒ termina en el mínimo global.
pub fn canonical_form_fast(g: &Coloring) -> Coloring {
    let cm = ColorMat::new(g);
    let mut best = greedy_form(&cm);
    loop {
        let mut st = fresh_state(&cm);
        let mut witness = Some(Vec::new());
        if finds_smaller(&mut st, 0, 0, &best, &mut witness) {
            best = witness.expect("witness pedido");
        } else {
            return Coloring::from_vec(g.n(), best);
        }
    }
}
