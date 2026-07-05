#!/usr/bin/env python3
"""Erdős #132, n=13 — perfiles de multiplicidad EXACTOS de los tres
13-point 6-distance sets oficiales de Szöllősi–Östergård (EJC 2020,
Theorem 16 = arXiv:1804.06040 Theorem 4.6; enunciados verbatim idénticos,
reconciliado 2026-07-03 contra ambos PDFs locales):

    E13(6) = { R13,  R12⁺ (12-gono regular + centro),  hexagrama regular + centro }

Reemplaza los perfiles float-1e-9 del forense (scoop-forensics.md §4) por
aritmética 100% exacta:

  - R13: argumento de órbitas (enteros puros) + lema de monotonía de cuerdas
    (2sin(jπ/13) estrictamente creciente en j=1..6 porque jπ/13 < π/2 y sin
    es estrictamente creciente en (0,π/2) — hecho analítico, sin cómputo).
  - R12⁺: cuerpo Q(√3) con Fraction (los vértices de R12 tienen coordenadas
    en {0, ±1/2, ±1, ±√3/2}).  Orden de clases por signo exacto en Q(√3).
  - hexagrama+centro: retícula triangular, normas de Loeschian (enteros).

Perfil de fallo para n=13 (ver reduction.md): fallo ⇔ toda multiplicidad
no-diámetro ≥ n+1 = 14.  Convención: vector (m₁,…,m₆) por distancia
DECRECIENTE, m₁ = multiplicidad del diámetro.

Opcional: si sympy está instalado, verifica además de forma independiente
que las 6 distancias² de R13 son distintas dos a dos (prueba exacta por
minimal_polynomial) y las igualdades trigonométricas de R12⁺.

Ejecutar:  python3 n13_profiles.py   (<1 s, sin dependencias)
"""

from fractions import Fraction as F
from itertools import combinations
import math
import sys

N = 13
FAIL_THRESHOLD = N + 1  # 14


# ---------------------------------------------------------------- Q(√3) exacto
class Q3:
    """a + b·√3 con a,b ∈ Q.  Igualdad y signo exactos."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        o = _q3(o)
        return Q3(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        o = _q3(o)
        return Q3(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        o = _q3(o)
        return Q3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    __radd__ = __add__
    __rmul__ = __mul__

    def __neg__(self):
        return Q3(-self.a, -self.b)

    def __eq__(self, o):
        o = _q3(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def sign(self):
        a, b = self.a, self.b
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if a > 0 and b > 0:
            return 1
        if a < 0 and b < 0:
            return -1
        if a > 0:  # b<0: signo de a²−3b²
            return 1 if a * a > 3 * b * b else (-1 if a * a < 3 * b * b else 0)
        return 1 if 3 * b * b > a * a else (-1 if 3 * b * b < a * a else 0)

    def __gt__(self, o):
        return (self - _q3(o)).sign() > 0

    def __float__(self):
        return float(self.a) + float(self.b) * 3 ** 0.5

    def __repr__(self):
        if self.b == 0:
            return f"{self.a}"
        if self.a == 0:
            return f"{self.b}√3"
        return f"({self.a}{'+' if self.b > 0 else ''}{self.b}√3)"


def _q3(x):
    return x if isinstance(x, Q3) else Q3(x)


def profile_q3(points):
    """Clases de distancia² exactas ordenadas por distancia DECRECIENTE."""
    mult = {}
    for p, q in combinations(points, 2):
        dx, dy = p[0] - q[0], p[1] - q[1]
        sq = dx * dx + dy * dy
        for k in mult:
            if k == sq:
                mult[k] += 1
                break
        else:
            mult[sq] = 1
    ordered = []
    for k in mult:  # insertion sort con comparación exacta
        i = 0
        while i < len(ordered) and (ordered[i] - k).sign() > 0:
            i += 1
        ordered.insert(i, k)
    return ordered, [mult[k] for k in ordered]


def verdict(name, keys, mults, extra=""):
    assert sum(mults) == 78, (name, mults)  # C(13,2)
    nondiam = mults[1:]
    fails = all(m >= FAIL_THRESHOLD for m in nondiam)
    good = [m for m in mults if 1 <= m <= N]
    print(f"{name}")
    print(f"  distancias² (decreciente): {keys}")
    print(f"  perfil (m₁=diám, …, m₆) = {tuple(mults)}   Σ = {sum(mults)} = C(13,2) ✓")
    print(f"  mín multiplicidad no-diámetro = {min(nondiam)}  "
          f"(fallo requiere ≥ {FAIL_THRESHOLD})")
    print(f"  distancias 13-buenas (1 ≤ m ≤ 13): {len(good)}  {sorted(good)}")
    print(f"  ¿perfil de fallo? {'SÍ — ¡CONTRAEJEMPLO!' if fails else 'NO'}")
    if extra:
        print(f"  {extra}")
    print()
    return fails


def r13():
    """R13 exacto por órbitas: sin coordenadas, enteros puros."""
    orb = {}
    for i, j in combinations(range(13), 2):
        d = min((i - j) % 13, (j - i) % 13)  # clase de diferencia 1..6
        orb[d] = orb.get(d, 0) + 1
    assert orb == {j: 13 for j in range(1, 7)}, orb
    # distancia de la clase j = 2sin(jπ/13); j=1..6 < 13/2 ⇒ jπ/13 ∈ (0, π/2)
    # ⇒ estrictamente creciente en j (sin es estrictamente creciente ahí).
    # Diámetro = clase j=6; TODAS las clases tienen multiplicidad 13.
    keys = "4sin²(6π/13) > 4sin²(5π/13) > … > 4sin²(π/13)"
    mults = [13] * 6
    # sanidad flotante (no criterio)
    fl = {}
    for i, j in combinations(range(13), 2):
        t = round((math.cos(2 * math.pi * i / 13) - math.cos(2 * math.pi * j / 13)) ** 2
                  + (math.sin(2 * math.pi * i / 13) - math.sin(2 * math.pi * j / 13)) ** 2, 9)
        fl[t] = fl.get(t, 0) + 1
    assert sorted(fl.values()) == [13] * 6
    return verdict(
        "R13 (13-gono regular) — EXACTO por órbitas {i,i+j mod 13}, j=1..6",
        keys, mults,
        "13 pares por clase; cuerdas 2sin(jπ/13) estrict. crecientes (analítico).")


def r12_plus():
    """R12⁺: 12-gono regular (circunradio 1) + centro, exacto en Q(√3)."""
    half = F(1, 2)
    s32 = Q3(0, half)  # √3/2
    cos_t = [Q3(1), s32, Q3(half), Q3(0), Q3(-half), -s32,
             Q3(-1), -s32, Q3(-half), Q3(0), Q3(half), s32]
    sin_t = [Q3(0), Q3(half), s32, Q3(1), s32, Q3(half),
             Q3(0), Q3(-half), -s32, Q3(-1), -s32, Q3(-half)]
    # sanidad: cos²+sin²=1 y son exactamente cos/sin(kπ/6)
    for k in range(12):
        assert cos_t[k] * cos_t[k] + sin_t[k] * sin_t[k] == Q3(1)
        assert abs(float(cos_t[k]) - math.cos(k * math.pi / 6)) < 1e-12
        assert abs(float(sin_t[k]) - math.sin(k * math.pi / 6)) < 1e-12
    pts = [(cos_t[k], sin_t[k]) for k in range(12)] + [(Q3(0), Q3(0))]
    keys, mults = profile_q3(pts)
    assert len(keys) == 6, f"R12⁺ tiene {len(keys)} distancias, no 6"
    # valores esperados: d² = 2−2cos(kπ/6): 4 > 2+√3 > 3 > 2 > 1 > 2−√3
    expected = [Q3(4), Q3(2, 1), Q3(3), Q3(2), Q3(1), Q3(2, -1)]
    assert keys == expected, keys
    assert mults == [6, 12, 12, 12, 24, 12], mults
    # la coincidencia estructural: centro→vértice (=1) cae en la clase de la
    # cuerda de paso 2 (|V0V2|² = (1−1/2)² + 3/4 = 1) — por eso son 6 clases
    v0, v2 = pts[0], pts[2]
    dx, dy = v0[0] - v2[0], v0[1] - v2[1]
    assert dx * dx + dy * dy == Q3(1)
    # desglose exacto de la clase d²=1: 12 cuerdas de paso 2 + 12 radios
    chords = sum(1 for a, b in combinations(range(12), 2)
                 if min((a - b) % 12, (b - a) % 12) == 2)
    assert chords == 12 and mults[4] == 24
    return verdict(
        "R12⁺ (12-gono regular + centro) — EXACTO en Q(√3)",
        keys, mults,
        "clase d²=1: 12 cuerdas de paso 2 + 12 radios = 24 (la coincidencia "
        "2sin(π/6)=1 que mantiene k=6).")


def hexagram_plus():
    """Hexagrama regular + centro: retícula triangular, Loeschian exacto."""
    pts = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1),      # hexágono
           (1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1),    # puntas
           (0, 0)]                                                   # centro
    assert len(set(pts)) == 13
    mult = {}
    for (a1, b1), (a2, b2) in combinations(pts, 2):
        da, db = a1 - a2, b1 - b2
        nrm = da * da + da * db + db * db
        mult[nrm] = mult.get(nrm, 0) + 1
    keys = sorted(mult, reverse=True)
    mults = [mult[k] for k in keys]
    assert keys == [12, 9, 7, 4, 3, 1], keys
    assert mults == [3, 6, 12, 15, 18, 24], mults
    return verdict(
        "Hexagrama regular + centro (⊂ L△) — EXACTO por normas de Loeschian",
        keys, mults,
        "= config de E-F 1996 p.116 / Wei 2012 Fig. 1; diámetro 2√3 entre "
        "puntas opuestas, multiplicidad 3.")


def sympy_crosscheck():
    try:
        import sympy
    except ImportError:
        print("sympy no disponible: capa opcional de verificación cruzada omitida")
        print("(los tres perfiles de arriba son exactos por sí mismos)\n")
        return
    from sympy import sin, cos, pi, Symbol, minimal_polynomial, sqrt, Rational
    x = Symbol("x")
    print(f"Verificación cruzada opcional con sympy {sympy.__version__}:")
    # R13: las 6 distancias² 4sin²(jπ/13) son distintas dos a dos (exacto)
    dsq = [4 * sin(j * pi / 13) ** 2 for j in range(1, 7)]
    for a, b in combinations(range(6), 2):
        assert minimal_polynomial(dsq[a] - dsq[b], x) != x
    print("  ✔ R13: 4sin²(jπ/13), j=1..6, distintas dos a dos "
          "(minimal_polynomial ≠ x)")
    # R12⁺: identidades usadas: 4sin²(kπ/12) = valores de Q(√3), y 2sin(π/6)=1
    expect = [2 - sqrt(3), 1, 2, 3, 2 + sqrt(3), 4]
    for k in range(1, 7):
        assert minimal_polynomial(4 * sin(k * pi / 12) ** 2 - expect[k - 1], x) == x
    print("  ✔ R12⁺: 4sin²(kπ/12) = {2−√3, 1, 2, 3, 2+√3, 4} y radio²=1=cuerda₂²"
          " (exacto)")
    print()


def main():
    print("=" * 74)
    print("Erdős #132, n=13 — perfiles exactos de E13(6) (S–Ö 2020, Thm 16/4.6)")
    print("perfil de fallo: toda multiplicidad no-diámetro ≥ 14")
    print("=" * 74 + "\n")
    any_fail = False
    any_fail |= r13()
    any_fail |= r12_plus()
    any_fail |= hexagram_plus()
    sympy_crosscheck()
    print("=" * 74)
    if any_fail:
        print("¡¡¡ ALERTA: alguna config de E13(6) tiene perfil de fallo — REVISAR !!!")
        sys.exit(2)
    print("VEREDICTO: ninguna de las 3 configs de E13(6) tiene el perfil de fallo")
    print("(mín no-diámetro: R13→13, R12⁺→12, hexagrama⁺→6; todas < 14).")
    print("Todas tienen ≥ 2 distancias 13-buenas (R13: 6, R12⁺: 5, hexagrama⁺: 3).")
    print("⇒ n=13 CERRADO módulo Theorem 16 de Szöllősi–Östergård 2020.")
    print("Los perfiles float del forense quedan CONFIRMADOS (como multiconjuntos);")
    print("corrección documental: en five_six_distance_sets_plane.json el campo")
    print('"multiplicity_profile_desc_by_distance" de R12⁺ está en orden ASCENDENTE;')
    print("el vector por distancia decreciente es (6,12,12,12,24,12).")


if __name__ == "__main__":
    main()
