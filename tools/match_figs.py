#!/usr/bin/env python3
"""Empareja las 16 figuras de retícula extraídas (figs.json) con las clases de
similitud halladas por la búsqueda exhaustiva de Rust (e10_M100.txt).

Reimplementación INDEPENDIENTE (Python) de la forma canónica módulo similitud:
- rot60(a,b) = (-b, a+b); reflect(a,b) = (a+b, -b)  [conjugación Eisenstein]
- reducción primitiva por gcd de Eisenstein
- forma canónica = min lexicográfico sobre 12 simetrías × traslación
Sirve de verificación cruzada del código Rust.
"""
import json, re, sys

def norm(p): return p[0]*p[0] + p[0]*p[1] + p[1]*p[1]
def sub(p,q): return (p[0]-q[0], p[1]-q[1])
def rot60(p): return (-p[1], p[0]+p[1])
def reflect(p): return (p[0]+p[1], -p[1])
def emul(z,w): return (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]+z[1]*w[1])

def ediv_round(z,w):
    n = norm(w)
    num = emul(z, reflect(w))
    def rd(a,b): return (2*a+b)//(2*b)
    return (rd(num[0],n), rd(num[1],n))

def egcd(z,w):
    while w != (0,0):
        q = ediv_round(z,w)
        r = sub(z, emul(q,w))
        z, w = w, r
    return z

def images(p):
    out = []
    q = p
    for _ in range(6):
        out.append(q)
        out.append(reflect(q))
        q = rot60(q)
    return out

def canonical_congruence(pts, only_rotations=False):
    best = None
    ims = [images(p) for p in pts]
    idxs = range(0,12,2) if only_rotations else range(12)
    # images list: [r0, refl r0, r1, refl r1, ...] -> rotaciones en pares
    for g in idxs:
        img = [im[g] for im in ims]
        m = min(img)
        img = sorted(sub(p,m) for p in img)
        if best is None or img < best:
            best = img
    return best

def primitive(pts):
    base = pts[0]
    diffs = [sub(p,base) for p in pts]
    g = (0,0)
    for d in diffs: g = egcd(g,d)
    if norm(g) <= 1: return diffs
    return [ediv_round(d,g) for d in diffs]

def canon_sim(pts): return canonical_congruence(primitive(pts))
def canon_dir(pts): return canonical_congruence(primitive(pts), only_rotations=True)

# --- clases Rust ---
rust = open('e10_M100.txt').read()
classes = []
for m in re.finditer(r'## clase (\d+)\npoints: \[(.*?)\]\n', rust):
    pts = [tuple(map(int, t)) for t in re.findall(r'\((-?\d+), (-?\d+)\)', m.group(2))]
    classes.append((int(m.group(1)), pts))
assert len(classes) == 15

canon2class = {}
for ci, pts in classes:
    c = tuple(canon_sim(pts))
    assert tuple(sorted(primitive(pts))) and c not in canon2class
    canon2class[c] = ci
    # verificación cruzada Python vs Rust: la forma canónica del representante
    # canónico debe ser él mismo
    assert list(map(list, canon_sim(pts))) == [list(p) for p in pts], f"clase {ci}: canónica Python != Rust"

# --- figuras extraídas ---
figs = json.load(open('figs.json'))
print("figura -> clase (similitud) | quiral respecto de clase (espejo?)")
assign = {}
for f in figs:
    if 'lattice_coords' not in f:
        continue
    pts = [tuple(p) for p in f['lattice_coords']]
    c = tuple(canon_sim(pts))
    ci = canon2class.get(c)
    assign[f['figure']] = ci
    # ¿la figura es la forma directa o el espejo del representante Rust?
    rep = dict(classes)[ci]
    same_orientation = canon_dir(pts) == canon_dir(rep)
    chiral = canon_dir(pts) != canon_dir([reflect(p) for p in pts])
    print(f"  2{f['figure']} -> clase {ci:2d} | orientación igual al rep: {same_orientation} | quiral: {chiral}")

print()
inv = {}
for fig, ci in assign.items():
    inv.setdefault(ci, []).append(fig)
dups = {ci: figs_ for ci, figs_ in inv.items() if len(figs_) > 1}
missing = [ci for ci, _ in classes if ci not in inv]
print(f"clases cubiertas: {len(inv)}/15; duplicados: {dups}; clases sin figura: {missing}")

# verificación directa c vs h
cpts = [tuple(p) for p in next(f for f in figs if f['figure']=='c')['lattice_coords']]
hpts = [tuple(p) for p in next(f for f in figs if f['figure']=='h')['lattice_coords']]
print(f"canon_sim(c) == canon_sim(h): {canon_sim(cpts) == canon_sim(hpts)}")
print(f"canon_dir(c) == canon_dir(h): {canon_dir(cpts) == canon_dir(hpts)} (si False y lo anterior True => son espejos)")
print(f"canon_dir(c) == canon_dir(reflect(h)): {canon_dir(cpts) == canon_dir([reflect(p) for p in hpts])}")
