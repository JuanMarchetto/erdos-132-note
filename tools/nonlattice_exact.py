#!/usr/bin/env python3
"""Perfiles de multiplicidad EXACTOS de las 4 configuraciones no-reticulares
de Wei EJC 2012 Thm 11: R9+, R10, R11-1, doble R5 concéntrico (Fig 2q).

Aritmética exacta en Q(√5) para R10 y doble-R5 (coordenadas polares con
ángulos múltiplos de 36°: cos(36k°) ∈ Q(√5); distancias² vía ley del coseno
quedan en Q(√5)). Sin flotantes en ningún camino de decisión para estos dos.

R9+ y R11-1: los cos(2πk/9), cos(2πk/11) NO viven en un cuerpo cuadrático;
su perfil se determina por el argumento combinatorio exacto:
 - En Rn, la clase de cuerdas k (1 ≤ k ≤ ⌊n/2⌋) tiene multiplicidad n si
   k < n/2 y n/2 si k = n/2; las longitudes 2R·sin(kπ/n) son estrictamente
   crecientes en k (sin es estrictamente creciente en [0, π/2]) => clases
   distintas dos a dos.
 - R9+: agrega el centro; la distancia centro-vértice R es distinta de toda
   cuerda: 2R·sin(kπ/9) = R ⟺ sin(kπ/9) = 1/2 ⟺ k = 3/2 ∉ Z. Perfil:
   (9,9,9,9) cuerdas + 9 radios = {9,9,9,9,9}, 5 distancias exactas.
 - R11-1: cada vértice de R11 participa en exactamente 2 pares de cada clase
   k ∈ {1..5}; al quitar un vértice cada clase pierde 2: 11-2 = 9.
   Perfil {9,9,9,9,9}, 5 distancias exactas.
(Se añade un chequeo numérico de sanidad no load-bearing con tol 1e-12.)
"""
from fractions import Fraction as F
import math, json

# ---------- Q(√5): números a + b√5 con a,b ∈ Q ----------
class Q5:
    __slots__ = ("a", "b")
    def __init__(self, a=0, b=0):
        self.a = F(a); self.b = F(b)
    def __add__(s, o): return Q5(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return Q5(s.a - o.a, s.b - o.b)
    def __mul__(s, o):
        return Q5(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)
    def __eq__(s, o): return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def __repr__(s):
        if s.b == 0: return f"{s.a}"
        return f"({s.a}{'+' if s.b > 0 else '-'}{abs(s.b)}√5)"
    def to_float(s): return float(s.a) + float(s.b) * math.sqrt(5)
    def __lt__(s, o):  # orden exacto: signo de (s-o) = a + b√5
        d = s - o
        if d.a == 0 and d.b == 0: return False
        # signo de a + b√5: casos por signos; si opuestos, comparar a² vs 5b²
        if d.b == 0: return d.a < 0
        if d.a == 0: return d.b < 0
        if d.a > 0 and d.b > 0: return False
        if d.a < 0 and d.b < 0: return True
        if d.a > 0:  # a>0, b<0: negativo ⟺ a² < 5b²
            return d.a * d.a < 5 * d.b * d.b
        return d.a * d.a > 5 * d.b * d.b  # a<0, b>0

HALF = F(1, 2)
# cos(36k°) exactos en Q(√5)
COS36 = Q5(F(1, 4), F(1, 4))     # (1+√5)/4
COS72 = Q5(F(-1, 4), F(1, 4))    # (−1+√5)/4
COS = {0: Q5(1), 36: COS36, 72: COS72, 108: Q5(0) - COS72, 144: Q5(0) - COS36,
       180: Q5(-1)}
for k in (216, 252, 288, 324): COS[k] = COS[360 - k]

def sq_dist_polar(r1, th1, r2, th2):
    """|p1-p2|² = r1² + r2² − 2 r1 r2 cos(Δθ), todo en Q(√5), θ en grados
    múltiplos de 36."""
    dth = (th1 - th2) % 360
    return r1 * r1 + r2 * r2 - Q5(2) * r1 * r2 * COS[dth]

def profile(points):
    """points: lista (r, θ). Devuelve dict {distancia²: multiplicidad} exacto."""
    prof = {}
    n = len(points)
    for i in range(n):
        for j in range(i + 1, n):
            d = sq_dist_polar(*points[i], *points[j])
            prof[d] = prof.get(d, 0) + 1
    return prof

def show(name, prof):
    items = sorted(prof.items(), key=lambda kv: kv[0].to_float())
    print(f"{name}: {len(items)} distancias distintas")
    for d, m in items:
        print(f"   d² = {d} ≈ {d.to_float():.6f}   mult = {m}")
    mults = [m for _, m in items]
    print(f"   perfil (por d² creciente): {mults}  suma={sum(mults)}")
    diam_mult = items[-1][1]
    print(f"   diámetro² = {items[-1][0]} con multiplicidad {diam_mult}")
    return mults

print("=" * 70)
print("R10 (decágono regular, R=1) — exacto en Q(√5)")
ONE = Q5(1)
r10 = [(ONE, 36 * k) for k in range(10)]
p = profile(r10)
m = show("R10", p)
assert sorted(m) == [5, 10, 10, 10, 10]

print()
print("=" * 70)
print("doble R5 concéntrico (Fig 2q): R5 exterior radio 1 en θ=90+72k*;")
print("R5 interior radio ρ = 1/φ² = (3−√5)/2, rotado 36° (pentagrama)")
print("(*los 90° de offset global no afectan Δθ; uso θ=72k y θ=36+72k)")
rho = Q5(F(3, 2), F(-1, 2))
# sanity exacta: ρ = 1/φ² ⟺ ρ·φ² = 1, φ² = (3+√5)/2
phi2 = Q5(F(3, 2), F(1, 2))
assert rho * phi2 == ONE
dbl = [(ONE, 72 * k) for k in range(5)] + [(rho, 36 + 72 * k) for k in range(5)]
p = profile(dbl)
m = show("doble R5 (ρ=1/φ², offset 36°)", p)
assert sorted(m) == [5, 5, 5, 15, 15]

# identidades exactas de las clases (documentación):
s2 = sq_dist_polar(ONE, 0, ONE, 72)          # lado del pentágono exterior
d2 = sq_dist_polar(ONE, 0, ONE, 144)         # diagonal exterior = diámetro
s2i = sq_dist_polar(rho, 36, rho, 108)       # lado interior
d2i = sq_dist_polar(rho, 36, rho, 180)       # diagonal interior
c1 = sq_dist_polar(ONE, 0, rho, 36)          # cruce Δθ=36
c2 = sq_dist_polar(ONE, 0, rho, 108)         # cruce Δθ=108
c3 = sq_dist_polar(ONE, 0, rho, 180)         # cruce Δθ=180
assert c1 == d2i, "cruce Δ36 coincide con diagonal interior"
assert c2 == s2, "cruce Δ108 coincide con lado exterior"
assert len({s2i, d2i, s2, c3, d2}) == 5
print("   identidades: cruce(Δ36)=diag_int, cruce(Δ108)=lado_ext (exactas)")

print()
print("=" * 70)
print("R9+ y R11−1 — argumento combinatorio exacto (ver docstring);")
print("chequeo numérico de sanidad (NO load-bearing):")

def num_profile(pts, tol=1e-9):
    ds = {}
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            d = math.hypot(pts[i][0] - pts[j][0], pts[i][1] - pts[j][1])
            for key in ds:
                if abs(key - d) < tol:
                    ds[key] += 1
                    break
            else:
                ds[d] = 1
    return sorted(ds.items())

r9p = [(math.cos(2 * math.pi * k / 9), math.sin(2 * math.pi * k / 9)) for k in range(9)] + [(0.0, 0.0)]
prof = num_profile(r9p)
print(f"R9+: {len(prof)} distancias, perfil {[m for _, m in prof]}")
assert [m for _, m in prof] == [9, 9, 9, 9, 9]

r11m1 = [(math.cos(2 * math.pi * k / 11), math.sin(2 * math.pi * k / 11)) for k in range(1, 11)]
prof = num_profile(r11m1)
print(f"R11−1: {len(prof)} distancias, perfil {[m for _, m in prof]}")
assert [m for _, m in prof] == [9, 9, 9, 9, 9]

print()
print("=" * 70)
print("VEREDICTO n=10: perfiles de las 4 configs no-reticulares:")
print("  R9+      {9,9,9,9,9}")
print("  R10      {10,10,10,10,5}")
print("  R11−1    {9,9,9,9,9}")
print("  dobleR5  {5,15,15,5,5}")
print("Ninguno es {1,11,11,11,11}.")
