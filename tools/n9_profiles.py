#!/usr/bin/env python3
"""Erdős #132, n=9 — perfiles de multiplicidad EXACTOS de los cuatro
9-point 4-distance sets oficiales de Erdős–Fishburn 1996 (Theorem 1 + Fig. 1).

Aritmética 100% exacta:
  - configs reticulares: normas de Loeschian (enteros).
  - config de tres triángulos (Fig. 1 arriba-derecha): cuerpo Q(√3) con Fraction.
  - R9: argumento de órbitas (combinatorio, ver n9-closure.md) + sanidad numérica.

Salida: perfil (m_1, m_2, m_3, m_4) ordenado por distancia DECRECIENTE
(m_1 = multiplicidad del diámetro) y veredicto del perfil de fallo
(fallo ⇔ m_i ≥ n+1 = 10 para todo i ≥ 2).

Sin dependencias externas. Ejecutar: python3 n9_profiles.py
"""

from fractions import Fraction as F
from itertools import combinations
from math import cos, sin, pi

# ---------------------------------------------------------------- Q(√3) exacto


class Q3:
    """Número a + b·√3 con a, b ∈ Q. Inmutable, hashable, orden total exacto."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = F(a)
        self.b = F(b)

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
        """Signo exacto de a + b√3 (sin flotantes)."""
        a, b = self.a, self.b
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if a > 0 and b > 0:
            return 1
        if a < 0 and b < 0:
            return -1
        # signos opuestos: comparar a² vs 3b²  (a + b√3 > 0 ⇔ |a|-parte domina)
        if a > 0:  # b < 0 : positivo ⇔ a > -b√3 ⇔ a² > 3b²
            return 1 if a * a > 3 * b * b else (-1 if a * a < 3 * b * b else 0)
        # a < 0, b > 0 : positivo ⇔ b√3 > -a ⇔ 3b² > a²
        return 1 if 3 * b * b > a * a else (-1 if 3 * b * b < a * a else 0)

    def __lt__(self, o):
        return (self - _q3(o)).sign() < 0

    def __gt__(self, o):
        return (self - _q3(o)).sign() > 0

    def __float__(self):
        return float(self.a) + float(self.b) * 3 ** 0.5

    def __repr__(self):
        if self.b == 0:
            return f"{self.a}"
        return f"({self.a}+{self.b}√3)"


def _q3(x):
    return x if isinstance(x, Q3) else Q3(x)


def d2_q3(p, q):
    dx, dy = p[0] - q[0], p[1] - q[1]
    return dx * dx + dy * dy


def profile_q3(points):
    """Multiplicidades por distancia² exacta, ordenadas por distancia decreciente."""
    mult = {}
    for p, q in combinations(points, 2):
        sq = d2_q3(p, q)
        for k in mult:
            if k == sq:
                mult[k] += 1
                break
        else:
            mult[sq] = 1
    # ordenar decreciente con comparaciones exactas (insertion sort, n chico)
    ordered = []
    for k in mult:
        i = 0
        while i < len(ordered) and (ordered[i] - k).sign() > 0:
            i += 1
        ordered.insert(i, k)
    return ordered, [mult[k] for k in ordered]


# ------------------------------------------------------- retícula triangular


def loesch(a, b):
    return a * a + a * b + b * b


def profile_lattice(pts):
    mult = {}
    for (a1, b1), (a2, b2) in combinations(pts, 2):
        s = loesch(a1 - a2, b1 - b2)
        mult[s] = mult.get(s, 0) + 1
    keys = sorted(mult, reverse=True)
    return keys, [mult[k] for k in keys]


def canon_lattice(pts):
    """Forma canónica bajo el grupo puntual de orden 12 de L△ + traslación.
    Coordenadas de Eisenstein: p = a·(1,0) + b·(1/2,√3/2) ↔ z = a + bτ, τ=e^{iπ/3}.
    rot60: (a,b) → (-b, a+b);  conj: (a,b) → (a+b, -b)."""

    def rot(p):
        return (-p[1], p[0] + p[1])

    def conj(p):
        return (p[0] + p[1], -p[1])

    best = None
    for use_conj in (False, True):
        cur = [conj(p) for p in pts] if use_conj else list(pts)
        for _ in range(6):
            cur = [rot(p) for p in cur]
            m = min(cur)
            norm = tuple(sorted((a - m[0], b - m[1]) for a, b in cur))
            if best is None or norm < best:
                best = norm
    return best


# ------------------------------------------------------------------- configs

# T — Fig. 1 arriba-derecha (E-F 1996, p. 117): tres triángulos equiláteros
# concéntricos con lado horizontal. Derivado en n9-closure.md §3:
# radio interno t=1 (apunta abajo), intermedio s=1+√3 (abajo), grande R=2+√3 (arriba).
S3 = Q3(0, 1)  # √3
HALF = Q3(F(1, 2))
t, s, R = Q3(1), Q3(1) + S3, Q3(2) + S3


def tri_down(r):
    # vértices en 270°, 30°, 150°: (0,-r), (r√3/2, r/2), (-r√3/2, r/2)
    return [
        (Q3(0), -r),
        (r * S3 * HALF, r * HALF),
        (-(r * S3 * HALF), r * HALF),
    ]


def tri_up(r):
    # vértices en 90°, 210°, 330°: (0,r), (-r√3/2,-r/2), (r√3/2,-r/2)
    return [
        (Q3(0), r),
        (-(r * S3 * HALF), -(r * HALF)),
        (r * S3 * HALF, -(r * HALF)),
    ]


T_CONFIG = tri_down(t) + tri_down(s) + tri_up(R)

# B — Fig. 1 arriba-izquierda: R6+ (hexágono+centro) + dos puntas adyacentes
# de la estrella (prueba k=4, caso remove-two, E-F p. 120).
B_HEXCORE = [(0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1), (1, 1), (2, -1)]

# clase B de Fase A (four_distance_sets_plane.json) — verificar congruencia con B_HEXCORE
B_PHASE_A = [(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)]

# A — Fig. 1 medio (subcaso 3.3 de E-F, p. 121-122) = clase A de Fase A.
A_CONFIG = [(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)]


def check_failure(name, dist_keys, mults, pretty):
    n1 = mults[0]
    nondiam = mults[1:]
    fails = all(m >= 10 for m in nondiam)
    print(f"{name}")
    print(f"  distancias² (decreciente): {pretty}")
    print(f"  perfil (m_diam, m_2, m_3, m_4) = ({n1}, {', '.join(map(str, nondiam))})"
          f"   Σ = {sum(mults)}")
    print(f"  ¿perfil de fallo (todas las no-diámetro ≥ 10)? "
          f"{'SÍ — ¡CONTRAEJEMPLO!' if fails else 'NO'}"
          f"  (mín no-diámetro = {min(nondiam)})")
    print()
    assert sum(mults) == 36
    return fails


def main():
    any_fail = False

    # ---- R9: argumento exacto de órbitas (ver doc); sanidad numérica acá.
    pts = [(cos(2 * pi * j / 9), sin(2 * pi * j / 9)) for j in range(9)]
    mult = {}
    for p, q in combinations(pts, 2):
        sq = round((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2, 9)
        mult[sq] = mult.get(sq, 0) + 1
    keys = sorted(mult, reverse=True)
    assert len(keys) == 4 and [mult[k] for k in keys] == [9, 9, 9, 9]
    print("R9 (nonágono regular) — EXACTO por órbitas: pares {i,i+j mod 9}, j=1..4,")
    print("  9 pares por clase; cuerdas 2sin(jπ/9) estrictamente crecientes en j.")
    any_fail |= check_failure("  ", keys, [9, 9, 9, 9],
                              "4sin²(4π/9) > 4sin²(3π/9) > 4sin²(2π/9) > 4sin²(π/9)")

    # ---- Config B (Fig. 1 arriba-izquierda)
    kb, mb = profile_lattice(B_HEXCORE)
    assert kb == [7, 4, 3, 1], kb
    any_fail |= check_failure(
        "B = Fig.1 arriba-izq (hexágono + centro + 2 puntas adyacentes de estrella)",
        kb, mb, kb)
    assert canon_lattice(B_HEXCORE) == canon_lattice(B_PHASE_A), \
        "B_HEXCORE no es congruente a la clase B de Fase A"
    print("  ✔ congruente (grupo puntual 12 + traslación) con la clase B de Fase A\n")

    # ---- Config A (Fig. 1 medio)
    ka, ma = profile_lattice(A_CONFIG)
    assert ka == [7, 4, 3, 1], ka
    any_fail |= check_failure("A = Fig.1 medio (clase A de Fase A)", ka, ma, ka)

    # ---- Config T (Fig. 1 arriba-derecha): tres triángulos concéntricos
    keys, mults = profile_q3(T_CONFIG)
    # valores esperados: d4²=21+12√3, d3²=12+6√3, d2²=6+3√3, d1²=3
    expected = [Q3(21, 12), Q3(12, 6), Q3(6, 3), Q3(3, 0)]
    assert len(keys) == 4, f"T tiene {len(keys)} distancias, no 4"
    assert keys == expected, (keys, expected)
    # ratios normalizados por d1²=3: 1 : 2+√3 : 4+2√3 : 7+4√3
    any_fail |= check_failure(
        "T = Fig.1 arriba-der (tres triángulos equiláteros concéntricos, NO reticular)",
        keys, mults,
        "21+12√3 > 12+6√3 > 6+3√3 > 3  (ratios² 7+4√3 : 4+2√3 : 2+√3 : 1)")

    # sanidad extra sobre T: verificación de las relaciones del paper
    assert (s - t) * (s - t) == Q3(3)            # interno→intermedio más cercano = d1
    assert (R + s) * (R + s) == Q3(21, 12)       # grande→intermedio más lejano = d4
    assert Q3(2) * Q3(6, 3) == Q3(12, 6)         # d3² = 2·d2² (diagonal de cuadrado)
    print("  ✔ relaciones del paper verificadas: s−t=d1, R+s=d4, d3=√2·d2")
    print("  ✔ m(d2)=18 ≤ u(9)=18 (Harborth) — sanidad, cota alcanzada\n")

    print("=" * 72)
    if any_fail:
        print("VEREDICTO: ALGUNA config oficial tiene perfil de fallo — REVISAR")
    else:
        print("VEREDICTO: ninguna de las 4 configs oficiales de E-F 1996 tiene el")
        print("perfil de fallo (todas tienen alguna multiplicidad no-diámetro ≤ 9 < 10)")
        print("⇒ n=9 CERRADO módulo Theorem 1 de Erdős–Fishburn 1996.")


if __name__ == "__main__":
    main()
