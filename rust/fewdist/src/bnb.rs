//! B&B de factibilidad real sobre el simplex proyectivo (diseño §2.5,
//! módulo `bnb`) — el filtro E3.
//!
//! Decide sobre el sistema CM de un candidato (`cm::CmSystem`):
//!
//! - **`Infeasible(cert)`**: el B&B agotó el simplex — certificado
//!   exacto de vacuidad REAL (árbol de cajas con la restricción violada
//!   por hoja). Solo entonces se descarta el candidato.
//! - **`Unknown`**: quedó una caja sin refutar al agotar presupuesto
//!   (nodos/profundidad) o una caja puntual factible ⇒ RETENER.
//!   Sound: nunca se pierde un realizable.
//!
//! **Aritmética.** Las cajas tienen endpoints diádicos `k/2^d`. La
//! búsqueda evalúa en enteros escalados `i128` — EXACTO, sin redondeo:
//! los CM son homogéneos, así que comparar contra 0 no requiere
//! des-escalar; una guarda de profundidad (`i128_depth_cap`) garantiza
//! por construcción que ningún producto desborda. El VERIFICADOR de
//! certificados ([`verify_certificate`]) re-evalúa todo con la
//! aritmética diádica BigInt de `dyadic` (implementación independiente,
//! la pieza confiable): búsqueda rápida no confiada + verificación
//! lenta confiada.
//!
//! La poda por caja usa solo condiciones CERRADAS (CM₄ acotado lejos de
//! 0, CM₃ < 0, simplex vacío) — la distinción `y_j ≠ y_k` NUNCA poda
//! (diseño §2.5; las soluciones sombra en diagonales solo inflan los
//! retenidos, no rompen soundness).

use crate::cm::{CmSystem, Poly};
use crate::colorgraph::MAX_S;
use crate::dyadic::{DyInterval, Dyadic};

/// Parámetros del B&B.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BnbParams {
    /// Presupuesto de nodos procesados (agotado ⇒ `Unknown`).
    pub max_nodes: u64,
    /// Tope de profundidad por coordenada (bits del denominador común),
    /// además de la guarda automática de `i128`.
    pub max_coord_depth: u32,
}

impl Default for BnbParams {
    fn default() -> Self {
        BnbParams {
            max_nodes: 20_000,
            max_coord_depth: 30,
        }
    }
}

/// Nodo del certificado de infactibilidad (árbol de cajas del diseño
/// §2.5: "árbol de cajas + restricción violada por caja").
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CertNode {
    /// La caja no toca el hiperplano `Σ y = 1` (propagación exacta).
    EmptySimplex,
    /// La restricción global `c` (índice: `ges` primero, `eqs` después)
    /// está violada en toda la caja (apretada).
    Violated(u16),
    /// Bisección de la coordenada `dim` por el punto medio.
    Split {
        dim: u8,
        lo: Box<CertNode>,
        hi: Box<CertNode>,
    },
}

/// Certificado exacto de vacuidad real del sistema sobre el simplex.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Certificate {
    pub root: CertNode,
}

/// Por qué el B&B retuvo (informativo; cualquier `Unknown` ⇒ retener).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnknownReason {
    /// Presupuesto de nodos agotado.
    NodeBudget,
    /// Tope de profundidad (parámetro o guarda i128).
    DepthCap,
    /// Caja puntual que satisface todas las restricciones — el sistema
    /// CERRADO tiene una solución real exacta en ese punto.
    FeasiblePoint,
}

/// Caja superviviente (hint para la certificación de hoja, E4).
#[derive(Debug, Clone)]
pub struct UnknownInfo {
    pub reason: UnknownReason,
    pub nodes_used: u64,
    /// Denominador común `2^d` y numeradores `lo/hi` por variable.
    pub d: u32,
    pub lo: Vec<u64>,
    pub hi: Vec<u64>,
}

/// Veredicto del filtro E3 sobre un candidato.
#[derive(Debug, Clone)]
pub enum Verdict {
    /// Vacuidad real certificada ⇒ descartar.
    Infeasible(Certificate),
    /// Sin refutación ⇒ retener (sound).
    Unknown(UnknownInfo),
}

impl Verdict {
    pub fn is_infeasible(&self) -> bool {
        matches!(self, Verdict::Infeasible(_))
    }
}

/// Profundidad máxima segura del camino `i128`. Presupuesto de bits
/// (peor caso, forma de valor medio incluida):
///
/// - extensión natural: `|P(caja)|·2^{deg·d} ≤ Σ|c|·2^{deg·d}`;
/// - punto medio (escala `2^{d+1}`): `≤ Σ|c|·2^{deg·(d+1)}`;
/// - radio MV alineado: `Σ_v |∇_v P|·w_v/2 · 2^{deg−1}` con
///   `Σ_v Σ|c_{∇v}| = deg·Σ|c|` ⇒ `≤ deg·Σ|c|·2^{deg·(d+1)}`.
///
/// Con `deg·(d+1) + bits(Σ|c|) + 4 ≤ 126` nada desborda (el `+4`
/// absorbe `deg ≤ 5` como factor y la suma centro±radio).
pub fn i128_depth_cap(sys: &CmSystem) -> u32 {
    let bits = 64 - sys.max_abs_coef_sum().leading_zeros();
    let deg = u32::from(sys.max_degree().max(1));
    ((122 - bits) / deg).saturating_sub(1)
}

/// Caja: numeradores `lo/hi` sobre el denominador común `2^d`.
#[derive(Clone)]
struct IBox {
    d: u32,
    lo: Vec<u64>,
    hi: Vec<u64>,
}

impl IBox {
    fn root(nvars: usize) -> IBox {
        IBox {
            d: 0,
            lo: vec![0; nvars],
            hi: vec![1; nvars],
        }
    }

    /// Propagación del simplex `Σ y = 1` (UNA pasada, cotas desde los
    /// valores originales — determinista; el verificador la replica en
    /// diádicos). Devuelve `false` si la caja quedó vacía.
    fn tighten(&mut self) -> bool {
        let one: i128 = 1i128 << self.d;
        let s_lo: i128 = self.lo.iter().map(|&x| x as i128).sum();
        let s_hi: i128 = self.hi.iter().map(|&x| x as i128).sum();
        if s_lo > one || s_hi < one {
            return false;
        }
        for j in 0..self.lo.len() {
            let ub = one - (s_lo - self.lo[j] as i128);
            let lb = one - (s_hi - self.hi[j] as i128);
            let mut l = self.lo[j] as i128;
            let mut h = self.hi[j] as i128;
            if ub < h {
                h = ub;
            }
            if lb > l {
                l = lb;
            }
            if l > h {
                return false;
            }
            self.lo[j] = l as u64;
            self.hi[j] = h as u64;
        }
        true
    }

    /// Coordenada más ancha (empate: menor índice) y su ancho.
    fn widest(&self) -> (usize, u64) {
        let mut dim = 0;
        let mut w = 0u64;
        for j in 0..self.lo.len() {
            let wj = self.hi[j] - self.lo[j];
            if wj > w {
                w = wj;
                dim = j;
            }
        }
        (dim, w)
    }

    /// Bisecta `dim` por el punto medio; devuelve (mitad baja, mitad
    /// alta), cada una re-normalizada (denominador mínimo).
    fn split(&self, dim: usize) -> (IBox, IBox) {
        let mut a = IBox {
            d: self.d + 1,
            lo: self.lo.iter().map(|&x| x << 1).collect(),
            hi: self.hi.iter().map(|&x| x << 1).collect(),
        };
        let mut b = a.clone();
        let mid = self.lo[dim] + self.hi[dim]; // = 2·punto medio
        a.hi[dim] = mid;
        b.lo[dim] = mid;
        a.reduce();
        b.reduce();
        (a, b)
    }

    /// Normaliza al denominador mínimo (divide por el 2^k común).
    fn reduce(&mut self) {
        let mut tz = self.d;
        for &x in self.lo.iter().chain(self.hi.iter()) {
            if x != 0 {
                tz = tz.min(x.trailing_zeros());
            }
            if tz == 0 {
                return;
            }
        }
        self.d -= tz;
        for x in self.lo.iter_mut().chain(self.hi.iter_mut()) {
            *x >>= tz;
        }
    }
}

/// Potencias `lo^e, hi^e` (`e ≤ 5`) por variable, para una caja.
struct PowTable {
    plo: [[u128; 6]; MAX_S],
    phi: [[u128; 6]; MAX_S],
}

impl PowTable {
    /// `max_deg`: no construir potencias más allá del grado máximo del
    /// sistema (la guarda de profundidad garantiza que `x^max_deg` no
    /// desborda; potencias mayores podrían).
    fn build(b: &IBox, max_deg: usize) -> PowTable {
        let mut t = PowTable {
            plo: [[1; 6]; MAX_S],
            phi: [[1; 6]; MAX_S],
        };
        for j in 0..b.lo.len() {
            let (l, h) = (b.lo[j] as u128, b.hi[j] as u128);
            for e in 1..=max_deg.min(5) {
                t.plo[j][e] = t.plo[j][e - 1] * l;
                t.phi[j][e] = t.phi[j][e - 1] * h;
            }
        }
        t
    }
}

/// Potencias del punto medio (numeradores `lo+hi` a escala `2^{d+1}`).
struct MidPows {
    p: [[u128; 6]; MAX_S],
}

impl MidPows {
    fn build(b: &IBox, max_deg: usize) -> MidPows {
        let mut t = MidPows { p: [[1; 6]; MAX_S] };
        for j in 0..b.lo.len() {
            let m = (b.lo[j] + b.hi[j]) as u128; // escala 2^{d+1}
            for e in 1..=max_deg.min(5) {
                t.p[j][e] = t.p[j][e - 1] * m;
            }
        }
        t
    }
}

/// Evaluación exacta del polinomio en el punto medio (escalado
/// `2^{(d+1)·deg}`).
fn eval_mid(p: &Poly, mid: &MidPows) -> i128 {
    let mut acc: i128 = 0;
    for t in &p.terms {
        let mut m: u128 = 1;
        for (v, &e) in t.exps.iter().enumerate() {
            if e > 0 {
                m *= mid.p[v][e as usize];
            }
        }
        acc += t.coef as i128 * m as i128;
    }
    acc
}

/// Evaluación por intervalos del polinomio sobre la caja (variables no
/// negativas), en enteros escalados: devuelve `[lo, hi] · 2^{deg·d}`.
/// EXACTA; la guarda de profundidad garantiza que no desborda.
fn eval_scaled(p: &Poly, pows: &PowTable) -> (i128, i128) {
    let mut acc_lo: i128 = 0;
    let mut acc_hi: i128 = 0;
    for t in &p.terms {
        let mut mlo: u128 = 1;
        let mut mhi: u128 = 1;
        for (v, &e) in t.exps.iter().enumerate() {
            if e > 0 {
                mlo *= pows.plo[v][e as usize];
                mhi *= pows.phi[v][e as usize];
            }
        }
        let c = t.coef as i128;
        if t.coef >= 0 {
            acc_lo += c * mlo as i128;
            acc_hi += c * mhi as i128;
        } else {
            acc_lo += c * mhi as i128;
            acc_hi += c * mlo as i128;
        }
    }
    (acc_lo, acc_hi)
}

/// Restricción preparada: polinomio + gradiente disperso (solo las
/// variables presentes), para la forma de valor medio.
struct Prepared {
    /// `true` = desigualdad `≥ 0` (CM₃); `false` = ecuación `= 0`.
    is_ge: bool,
    p: Poly,
    deg: usize,
    grads: Vec<(usize, Poly)>,
}

fn prepare(sys: &CmSystem) -> Vec<Prepared> {
    sys.ges
        .iter()
        .map(|p| (true, p))
        .chain(sys.eqs.iter().map(|p| (false, p)))
        .map(|(is_ge, p)| {
            let grads = (0..sys.nvars)
                .filter_map(|v| {
                    let g = p.derivative(v);
                    (!g.is_zero()).then_some((v, g))
                })
                .collect();
            Prepared {
                is_ge,
                p: p.clone(),
                deg: p.degree() as usize,
                grads,
            }
        })
        .collect()
}

/// ¿La forma de valor medio excluye la región permitida en la caja?
/// `P(B) ⊆ P(m) + Σ_v ∇_vP(B)·(B_v − m_v)`, todo exacto en enteros
/// escalados; el centro está a escala `2^{(d+1)·deg}` y el radio
/// alineado con un shift de `deg − 1`.
fn mv_excludes(c: &Prepared, b: &IBox, pows: &PowTable, mid: &MidPows) -> bool {
    let center = eval_mid(&c.p, mid);
    let mut radius: i128 = 0;
    for (v, g) in &c.grads {
        let w = (b.hi[*v] - b.lo[*v]) as i128; // ancho·2^d (2·radio a 2^{d+1})
        if w == 0 {
            continue;
        }
        let (glo, ghi) = eval_scaled(g, pows);
        let gmax = glo.abs().max(ghi.abs());
        radius += gmax * w;
    }
    // alinear radio (escala deg·d + 1) al centro (escala deg·d + deg)
    let radius = radius << (c.deg - 1);
    if c.is_ge {
        center + radius < 0
    } else {
        center - radius > 0 || center + radius < 0
    }
}

struct Search<'a> {
    prep: &'a [Prepared],
    max_nodes: u64,
    depth_cap: u32,
    max_deg: usize,
    nodes: u64,
    /// Última restricción que podó (se prueba primero — localidad).
    hint: Option<u16>,
}

impl Search<'_> {
    /// Índice global de la primera restricción violada en la caja, si
    /// hay: extensión natural primero (ges: `hi < 0`; eqs:
    /// `0 ∉ [lo, hi]`), forma de valor medio si la natural no decide.
    fn violated(&mut self, b: &IBox) -> Option<u16> {
        let pows = PowTable::build(b, self.max_deg);
        let (prep, max_deg) = (self.prep, self.max_deg);
        let mut mid: Option<MidPows> = None;
        let check = |c: usize, mid: &mut Option<MidPows>| -> bool {
            let pc = &prep[c];
            if pc.is_ge {
                let (_, hi) = eval_scaled(&pc.p, &pows);
                if hi < 0 {
                    return true;
                }
            } else {
                let (lo, hi) = eval_scaled(&pc.p, &pows);
                if lo > 0 || hi < 0 {
                    return true;
                }
            }
            // forma de valor medio (gana cuando la caja ya es chica)
            if b.d >= 2 {
                let m = mid.get_or_insert_with(|| MidPows::build(b, max_deg));
                if mv_excludes(pc, b, &pows, m) {
                    return true;
                }
            }
            false
        };
        if let Some(h) = self.hint {
            if check(h as usize, &mut mid) {
                return Some(h);
            }
        }
        for c in 0..self.prep.len() {
            if Some(c as u16) == self.hint {
                continue;
            }
            if check(c, &mut mid) {
                self.hint = Some(c as u16);
                return Some(c as u16);
            }
        }
        None
    }

    fn dfs(&mut self, mut b: IBox) -> Result<CertNode, UnknownInfo> {
        self.nodes += 1;
        if self.nodes > self.max_nodes {
            return Err(self.unknown(UnknownReason::NodeBudget, &b));
        }
        if !b.tighten() {
            return Ok(CertNode::EmptySimplex);
        }
        if let Some(c) = self.violated(&b) {
            return Ok(CertNode::Violated(c));
        }
        let (dim, w) = b.widest();
        if w == 0 {
            // caja puntual factible: solución real exacta del sistema
            // cerrado — retener
            return Err(self.unknown(UnknownReason::FeasiblePoint, &b));
        }
        if b.d >= self.depth_cap {
            return Err(self.unknown(UnknownReason::DepthCap, &b));
        }
        let (a, c) = b.split(dim);
        let lo = self.dfs(a)?;
        let hi = self.dfs(c)?;
        Ok(CertNode::Split {
            dim: dim as u8,
            lo: Box::new(lo),
            hi: Box::new(hi),
        })
    }

    fn unknown(&self, reason: UnknownReason, b: &IBox) -> UnknownInfo {
        UnknownInfo {
            reason,
            nodes_used: self.nodes,
            d: b.d,
            lo: b.lo.clone(),
            hi: b.hi.clone(),
        }
    }
}

/// Filtro E3: factibilidad real del sistema CM sobre el simplex.
pub fn cm_feasible(sys: &CmSystem, params: &BnbParams) -> Verdict {
    assert!(sys.nvars >= 1 && sys.nvars <= MAX_S);
    if sys.eqs.is_empty() && sys.ges.is_empty() {
        // sin restricciones (n < 3 o todo trivial): retener
        return Verdict::Unknown(UnknownInfo {
            reason: UnknownReason::FeasiblePoint,
            nodes_used: 0,
            d: 0,
            lo: vec![0; sys.nvars],
            hi: vec![1; sys.nvars],
        });
    }
    let prep = prepare(sys);
    let mut search = Search {
        prep: &prep,
        max_nodes: params.max_nodes,
        depth_cap: params.max_coord_depth.min(i128_depth_cap(sys)).min(60),
        max_deg: sys.max_degree() as usize,
        nodes: 0,
        hint: None,
    };
    match search.dfs(IBox::root(sys.nvars)) {
        Ok(root) => Verdict::Infeasible(Certificate { root }),
        Err(info) => Verdict::Unknown(info),
    }
}

// ---------------------------------------------------------------------
// Verificación de certificados: re-evaluación INDEPENDIENTE con la
// aritmética diádica BigInt de `dyadic` (la pieza confiable).
// ---------------------------------------------------------------------

/// Réplica de `IBox::tighten` en diádicos exactos. `None` = caja vacía.
fn tighten_dyadic(cell: &[DyInterval]) -> Option<Vec<DyInterval>> {
    let one = Dyadic::one();
    let mut s_lo = Dyadic::zero();
    let mut s_hi = Dyadic::zero();
    for iv in cell {
        s_lo = s_lo.add(iv.lo());
        s_hi = s_hi.add(iv.hi());
    }
    if s_lo > one || s_hi < one {
        return None;
    }
    let mut out = Vec::with_capacity(cell.len());
    for iv in cell {
        let ub = one.sub(&s_lo.sub(iv.lo()));
        let lb = one.sub(&s_hi.sub(iv.hi()));
        let l = if lb > *iv.lo() { lb } else { iv.lo().clone() };
        let h = if ub < *iv.hi() { ub } else { iv.hi().clone() };
        if l > h {
            return None;
        }
        out.push(DyInterval::new(l, h));
    }
    Some(out)
}

/// Forma de valor medio en diádicos exactos:
/// `P(caja) ⊆ P(m) + Σ_v ∇_vP(caja)·[−w_v/2, w_v/2]`.
fn mv_interval_dyadic(p: &crate::cm::Poly, cell: &[DyInterval]) -> DyInterval {
    let half = Dyadic::from_ratio_pow2(1, 1);
    let mid: Vec<Dyadic> = cell
        .iter()
        .map(|iv| iv.lo().add(iv.hi()).mul(&half))
        .collect();
    let center = p.eval_dyadic_point(&mid);
    let mut radius = Dyadic::zero();
    for (v, iv) in cell.iter().enumerate() {
        let g = p.derivative(v);
        if g.is_zero() {
            continue;
        }
        let half_w = iv.hi().sub(iv.lo()).mul(&half);
        if half_w.is_zero() {
            continue;
        }
        let giv = g.eval_dyadic(cell);
        let gmax = {
            let a = giv.lo().neg().max(giv.lo().clone());
            let b = giv.hi().neg().max(giv.hi().clone());
            a.max(b)
        };
        radius = radius.add(&gmax.mul(&half_w));
    }
    DyInterval::new(center.sub(&radius), center.add(&radius))
}

/// ¿La restricción global `c` está refutada en la caja (apretada)?
/// Acepta refutación por extensión natural O por forma de valor medio
/// (ambas exactas y sound).
fn constraint_refuted_dyadic(sys: &CmSystem, c: usize, cell: &[DyInterval]) -> bool {
    let ng = sys.ges.len();
    if c < ng {
        let p = &sys.ges[c];
        p.eval_dyadic(cell).is_strictly_neg() || mv_interval_dyadic(p, cell).is_strictly_neg()
    } else if c < ng + sys.eqs.len() {
        let p = &sys.eqs[c - ng];
        !p.eval_dyadic(cell).contains_zero() || !mv_interval_dyadic(p, cell).contains_zero()
    } else {
        false
    }
}

fn verify_node(sys: &CmSystem, node: &CertNode, cell: &[DyInterval]) -> bool {
    let tight = tighten_dyadic(cell);
    match node {
        CertNode::EmptySimplex => tight.is_none(),
        CertNode::Violated(c) => {
            let Some(cell) = tight else { return false };
            constraint_refuted_dyadic(sys, *c as usize, &cell)
        }
        CertNode::Split { dim, lo, hi } => {
            let Some(cell) = tight else { return false };
            let dim = *dim as usize;
            if dim >= cell.len() {
                return false;
            }
            let half = Dyadic::from_ratio_pow2(1, 1);
            let mid = cell[dim].lo().add(cell[dim].hi()).mul(&half);
            let mut a = cell.clone();
            let mut b = cell;
            a[dim] = DyInterval::new(a[dim].lo().clone(), mid.clone());
            b[dim] = DyInterval::new(mid, b[dim].hi().clone());
            verify_node(sys, lo, &a) && verify_node(sys, hi, &b)
        }
    }
}

/// Verifica el certificado contra el sistema: recorre el árbol desde
/// `[0,1]^nvars` con diádicos BigInt y confirma cada poda. `true` ⟺ el
/// certificado prueba la vacuidad real del sistema sobre el simplex.
pub fn verify_certificate(sys: &CmSystem, cert: &Certificate) -> bool {
    let root: Vec<DyInterval> = (0..sys.nvars)
        .map(|_| DyInterval::new(Dyadic::zero(), Dyadic::one()))
        .collect();
    verify_node(sys, &cert.root, &root)
}

// ---------------------------------------------------------------------
// Serialización compacta del certificado (preorden).
// ---------------------------------------------------------------------

impl CertNode {
    fn write(&self, out: &mut Vec<u8>) {
        match self {
            CertNode::EmptySimplex => out.push(0),
            CertNode::Violated(c) => {
                out.push(1);
                out.extend_from_slice(&c.to_le_bytes());
            }
            CertNode::Split { dim, lo, hi } => {
                out.push(2);
                out.push(*dim);
                lo.write(out);
                hi.write(out);
            }
        }
    }

    fn read(buf: &[u8], pos: &mut usize) -> Option<CertNode> {
        let tag = *buf.get(*pos)?;
        *pos += 1;
        match tag {
            0 => Some(CertNode::EmptySimplex),
            1 => {
                let b = buf.get(*pos..*pos + 2)?;
                *pos += 2;
                Some(CertNode::Violated(u16::from_le_bytes([b[0], b[1]])))
            }
            2 => {
                let dim = *buf.get(*pos)?;
                *pos += 1;
                let lo = CertNode::read(buf, pos)?;
                let hi = CertNode::read(buf, pos)?;
                Some(CertNode::Split {
                    dim,
                    lo: Box::new(lo),
                    hi: Box::new(hi),
                })
            }
            _ => None,
        }
    }
}

impl Certificate {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.root.write(&mut out);
        out
    }

    /// Deserializa (debe consumir el buffer completo).
    pub fn from_bytes(buf: &[u8]) -> Option<Certificate> {
        let mut pos = 0;
        let root = CertNode::read(buf, &mut pos)?;
        (pos == buf.len()).then_some(Certificate { root })
    }
}
