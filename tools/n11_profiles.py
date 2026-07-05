#!/usr/bin/env python3
"""Erdős #132, n=11 — perfiles de multiplicidad EXACTOS de las cuatro clases de
E11(5) (Wei 2011, Ars Combinatoria 102, Theorem 13) y chequeo de las ventanas
T1 (fallo directo n=11) y T2 (descenso n=12 ∧ k=6).

Aritmética 100% exacta, cero flotantes decisorios:
  - las 3 clases reticulares: normas de Loeschian a²+ab+b² (enteros puros),
    recomputando los 55 pares desde las coordenadas del JSON canónico
    `literature/eleven_point_five_distance.json` (y cotejando contra las del
    enumerador `wei-xcheck/results/e11_lattice.json`);
  - R11: argumento de órbitas de C11 ≤ D11 (combinatorio puro, ver
    n11-wei-closure.md §3) + derivación entera del polinomio de distancias²
    (mín. polinomio de 2cos(2π/11) vía z⁻⁵Φ₁₁(z) con la recursión
    T_k = y·T_{k-1} − T_{k-2}, luego y → 2−u) + criterio de Eisenstein en 11.

Ventanas (definiciones EXACTAS de math/reduction.md y phase-c-design.md §1.1-1.2;
perfil = (m₁,…,m₅) ordenado por distancia DECRECIENTE, m₁ = mult. del diámetro):
  T1: m₁ ∈ [2,7]  y  mᵢ ≥ 12 para i ≥ 2         (perfil de contraejemplo n=11)
  T2: mᵢ ∈ [3,13] para todo i  y  m₁ ∈ [3,11]   (perfil heredado del descenso
                                                  n=12, k=6, vector (1,13⁵))

Sin dependencias externas. Ejecutar: python3 n11_profiles.py
(sale con código 0 y "TODO OK" sólo si TODAS las verificaciones pasan)
"""

import json
import os
import sys
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
LIT = os.path.join(HERE, "..", "literature")
XCHECK = os.path.join(HERE, "..", "wei-xcheck", "results")

FAILURES = []


def check(cond, msg):
    tag = "ok" if cond else "FALLO"
    print(f"  [{tag}] {msg}")
    if not cond:
        FAILURES.append(msg)


# ------------------------------------------------------- clases reticulares

def loeschian(p, q):
    """Distancia² exacta entre puntos reticulares p=(a,b), q=(c,d) de L△
    con embedding (a,b) ↦ a·(1,0) + b·(1/2,√3/2): norma de Loeschian de la
    diferencia, x² + xy + y² ∈ Z. Entero puro."""
    x, y = p[0] - q[0], p[1] - q[1]
    return x * x + x * y + y * y


def lattice_profile(coords):
    """Multiplicidades exactas de los C(11,2)=55 pares. Devuelve dict d²→mult."""
    mult = {}
    for p, q in combinations(coords, 2):
        s = loeschian(p, q)
        assert s > 0, "puntos repetidos"
        mult[s] = mult.get(s, 0) + 1
    return mult


# ------------------------------------------------------- R11 (combinatorio)

def r11_orbit_multiplicities():
    """Pares {i,j} ⊂ Z/11 clasificados por el paso s = min(±(i−j) mod 11).
    La distancia |v_i v_j| del 11-ágono regular depende sólo de s (rotación).
    Conteo entero puro de las 5 clases de paso."""
    counts = {}
    for i, j in combinations(range(11), 2):
        s = min((i - j) % 11, (j - i) % 11)
        counts[s] = counts.get(s, 0) + 1
    return counts


def poly_mul(p, q):
    """Producto de polinomios con coeficientes enteros (listas, grado ascendente)."""
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def r11_sqdist_polynomial():
    """Polinomio mónico de grado 5 (coef. enteros) cuyas raíces son las 5
    distancias² del 11-ágono regular de radio 1:
      u_s = |v_0 v_s|² = 2 − 2cos(2πs/11),  s = 1..5.

    Derivación entera:
    (1) x_s := 2cos(2πs/11) = ζ^s + ζ^{-s} (ζ = e^{2πi/11}) para s=1..5 son las
        raíces de P(y) := z⁻⁵·Φ₁₁(z) reescrito en y = z + z⁻¹, porque
        Φ₁₁(z) = Σ_{j=0}^{10} z^j y z⁻⁵Σz^j = 1 + Σ_{k=1}^{5}(z^k + z^{-k}).
        Con T_0 = 2, T_1 = y, T_k = y·T_{k-1} − T_{k-2} (z^k + z^{-k} = T_k(y)):
        P(y) = 1 + T_1 + ... + T_5, coeficientes enteros.
    (2) u_s = 2 − x_s ⇒ el polinomio buscado es ±P(2−u), normalizado mónico.
    """
    T = [[2], [0, 1]]  # T_0 = 2, T_1 = y
    for _ in range(2, 6):
        T.append(poly_add(poly_mul([0, 1], T[-1]), [-c for c in T[-2]]))
    P = [1]
    for k in range(1, 6):
        P = poly_add(P, T[k])
    # sustitución y = 2 - u por Horner sobre polinomios en u
    two_minus_u = [2, -1]
    Q = [P[-1]]
    for c in reversed(P[:-1]):
        Q = poly_add(poly_mul(Q, two_minus_u), [c])
    if Q[-1] < 0:
        Q = [-c for c in Q]
    return P, Q


def eisenstein(poly, p):
    """Criterio de Eisenstein en el primo p para un polinomio mónico
    (lista de coeficientes enteros, grado ascendente)."""
    lead = poly[-1]
    return (
        lead % p != 0
        and all(c % p == 0 for c in poly[:-1])
        and poly[0] % (p * p) != 0
    )


# ------------------------------------------------------- ventanas T1 / T2

def in_T1(profile_dec):
    """T1 (reduction.md n=11 / phase-c-design §1.1): m₁ ∈ [2,7], mᵢ ≥ 12 (i≥2)."""
    m1, rest = profile_dec[0], profile_dec[1:]
    return 2 <= m1 <= 7 and all(m >= 12 for m in rest)


def in_T2(profile_dec):
    """T2 (phase-c-design §1.2): mᵢ ∈ [3,13] para todo i, y m₁ ∈ [3,11]."""
    m1 = profile_dec[0]
    return all(3 <= m <= 13 for m in profile_dec) and 3 <= m1 <= 11


# ------------------------------------------------------- main

def main():
    with open(os.path.join(LIT, "eleven_point_five_distance.json")) as f:
        canon = json.load(f)
    with open(os.path.join(XCHECK, "e11_lattice.json")) as f:
        xchk = json.load(f)

    profiles = {}  # nombre → perfil por distancia DECRECIENTE

    print("== Clases reticulares (aritmética Loeschian entera, 55 pares c/u) ==")
    for cls in canon["lattice_classes"]:
        cid = cls["class_id"]
        coords = [tuple(p) for p in cls["lattice_coords_a_b"]]
        name = f"clase {cid}"
        check(len(coords) == 11 and len(set(coords)) == 11,
              f"{name}: 11 puntos distintos")
        mult = lattice_profile(coords)
        total = sum(mult.values())
        check(total == 55, f"{name}: Σ multiplicidades = {total} (esperado 55)")
        check(sorted(mult) == [1, 3, 4, 7, 9],
              f"{name}: exactamente 5 distancias², = {{1,3,4,7,9}} (obtenido {sorted(mult)})")
        inc = [mult[s] for s in sorted(mult)]
        check(inc == cls["mult_vector_by_increasing_sqdist"],
              f"{name}: multiplicidades por d² creciente {inc} == JSON canónico")
        dec = [mult[s] for s in sorted(mult, reverse=True)]
        check(dec[0] == cls["diameter_multiplicity"],
              f"{name}: mult. del diámetro (d²=9) = {dec[0]} == JSON")
        xcls = next(c for c in xchk["classes"] if c["class_id"] == cid)
        check([tuple(p) for p in xcls["lattice_coords_a_b"]] == coords,
              f"{name}: coordenadas == enumerador wei-xcheck")
        profiles[name] = tuple(dec)
        print(f"    perfil por distancia DECRECIENTE: {tuple(dec)}")

    print("\n== R11 (órbitas de C11 ≤ D11 + polinomio exacto) ==")
    counts = r11_orbit_multiplicities()
    check(sorted(counts) == [1, 2, 3, 4, 5],
          f"R11: clases de paso = {sorted(counts)} (esperado 1..5)")
    check(all(counts[s] == 11 for s in counts),
          f"R11: cada clase de paso tiene exactamente 11 pares ({counts})")
    check(sum(counts.values()) == 55, "R11: Σ = 55 = C(11,2)")
    P, Q = r11_sqdist_polynomial()
    check(P == [1, 3, -3, -4, 1, 1],
          f"mín. polinomio de 2cos(2π/11): y⁵+y⁴−4y³−3y²+3y+1 (obtenido {P[::-1]})")
    check(Q == [-11, 55, -77, 44, -11, 1],
          f"polinomio de distancias²: u⁵−11u⁴+44u³−77u²+55u−11 (obtenido {Q[::-1]})")
    check(eisenstein(Q, 11),
          "Eisenstein en 11 ⇒ irreducible ⇒ separable ⇒ las 5 distancias² son distintas")
    profiles["R11"] = (11, 11, 11, 11, 11)
    print(f"    perfil por distancia DECRECIENTE: {profiles['R11']}")

    print("\n== Ventanas ==")
    print("  T1 = {m₁ ∈ [2,7], mᵢ ≥ 12 para i ≥ 2}   (contraejemplo directo n=11)")
    print("  T2 = {mᵢ ∈ [3,13] ∀i, m₁ ∈ [3,11]}      (descenso n=12, k=6)")
    t1_hits, t2_hits = [], []
    for name, prof in profiles.items():
        t1, t2 = in_T1(prof), in_T2(prof)
        if t1:
            t1_hits.append(name)
        if t2:
            t2_hits.append(name)
        print(f"    {name:8s} {str(prof):24s} T1: {'SÍ' if t1 else 'no':3s} T2: {'SÍ' if t2 else 'no'}")
    check(t1_hits == [], f"ventana T1 vacía (hits: {t1_hits or 'ninguno'})")
    check(t2_hits == ["R11"], f"ventana T2 = {{R11}} (hits: {t2_hits})")

    print()
    if FAILURES:
        print(f"FALLARON {len(FAILURES)} CHEQUEOS:")
        for m in FAILURES:
            print(f"  - {m}")
        sys.exit(1)
    print("TODO OK — T1: NINGUNA clase (n=11 CERRADO módulo Wei 2011); "
          "T2: sólo R11 (única candidata para extend12).")


if __name__ == "__main__":
    main()
