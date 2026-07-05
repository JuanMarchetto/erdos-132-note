#!/usr/bin/env python3
"""Erdős #132, n=8 — cierre por Ruta B (descenso por arista-diámetro).

Contexto (ver 132/math/reduction.md y 132/math/n8-closure.md):
  Si la conjetura falla en n=8, el conjunto P tiene perfil rígido (1,9,9,9)
  (k=4, diámetro de multiplicidad 1).  Lema 2 (descenso) con (H1) m_i=9≥8 y
  (H2) d=1 ⇒ borrar un extremo v de la única arista-diámetro deja P' = 7
  puntos con EXACTAMENTE 3 distancias ⇒ (E-F 1996, Theorem 1) P' ≅ R7 o R6⁺.

Este script decide, con aritmética 100% exacta, si existe un punto v que
extienda alguna de esas bases al perfil (1,9,9,9):

  PARTE 0: R6⁺ muere por conteo puro (m=12>9 ⇒ grado requerido negativo).
  PARTE 1 (ruta estructural, COMPLETA): para la base R7, v debe tener
    exactamente 2 vértices en cada clase de distancia ⇒ v está en la
    mediatriz de cada par ⇒ tres rectas por el circuncentro O ⇒ v=O o las
    tres mediatrices son UNA recta por O ⇒ enumeración finita: particiones
    de Z_7 en 3 pares + singleton con sumas congruentes mod 7 (son
    exactamente 7: los espejos por cada eje de simetría) × 6 asignaciones
    de distancias.  Todo en el cuerpo cúbico K = Q(2cos(π/7)).
  PARTE 2 (ruta bruta, redundante, la del Corolario B literal): TODOS los
    candidatos v = intersección de dos circunferencias (centros en los 7
    vértices, radios en las 3 distancias de R7): 21 pares × 9 radios ×
    ≤2 puntos.  Todo en K(√Δ) con Δ ∈ K por caso — sin flotantes.
  PARTE 3 (opcional, si sympy está instalado): re-verificación INDEPENDIENTE
    de la Parte 1 con sympy (minimal_polynomial + QQ.algebraic_field), y de
    las tablas trigonométricas usadas por ambas partes.

Aritmética exacta:
  - K = Q(y), y = 2cos(π/7), polinomio mínimo p(x) = x³ − x² − 2x + 1
    (irreducible sobre Q: no tiene raíces racionales ±1).  Elementos como
    ternas de Fraction en la base {1, y, y²}.
  - Signos de elementos ≠ 0: aislamiento racional de y por bisección de p
    en [9/5, 19/10] (p(9/5)<0<p(19/10), p estrictamente creciente ahí) +
    evaluación por intervalos con extremos racionales.  Sin flotantes como
    criterio: los floats solo aparecen en asserts de sanidad marcados.
  - Extensión cuadrática K(√Δ): pares (α, β) = α + β√Δ; igualdad y signo
    decididos exactamente en K (α+β√Δ=0 ⟺ sig(α)=−sig(β) y α²=β²Δ, etc.).

Escala: R7 con circunradio 1 (WLOG por semejanza; el perfil de
multiplicidades y todas las igualdades/desigualdades son invariantes).
Distancias² de R7: D_s = 4sin²(sπ/7) = 2 − 2cos(2sπ/7), s = 1,2,3.

Ejecutar:  python3 n8_descent.py        (~segundos, sin dependencias)
           (con sympy en el path corre además la Parte 3)
"""

from fractions import Fraction as F
from itertools import combinations, permutations
import math
import sys

# ============================================================ cuerpo K = Q(y)
# y = 2cos(π/7);  y³ = y² + 2y − 1;  y⁴ = 3y² + y − 1.

MINPOLY = (1, -2, -1, 1)  # p(x) = 1 − 2x − x² + x³ (coefs por grado 0..3)


def p_eval(x):
    """p(x) = x³ − x² − 2x + 1 con Fraction."""
    return x * x * x - x * x - 2 * x + 1


class K3:
    """Elemento a + b·y + c·y² de K = Q(y), y = 2cos(π/7)."""

    __slots__ = ("t",)

    def __init__(self, a=0, b=0, c=0):
        self.t = (F(a), F(b), F(c))

    # ---- aritmética
    def __add__(self, o):
        o = _k(o)
        return K3(self.t[0] + o.t[0], self.t[1] + o.t[1], self.t[2] + o.t[2])

    def __sub__(self, o):
        o = _k(o)
        return K3(self.t[0] - o.t[0], self.t[1] - o.t[1], self.t[2] - o.t[2])

    def __rsub__(self, o):
        return _k(o) - self

    def __neg__(self):
        return K3(-self.t[0], -self.t[1], -self.t[2])

    def __mul__(self, o):
        o = _k(o)
        a1, b1, c1 = self.t
        a2, b2, c2 = o.t
        r0 = a1 * a2
        r1 = a1 * b2 + b1 * a2
        r2 = a1 * c2 + b1 * b2 + c1 * a2
        r3 = b1 * c2 + c1 * b2
        r4 = c1 * c2
        # y³ = y² + 2y − 1 ;  y⁴ = 3y² + y − 1
        return K3(r0 - r3 - r4, r1 + 2 * r3 + r4, r2 + r3 + 3 * r4)

    __radd__ = __add__
    __rmul__ = __mul__

    def __truediv__(self, o):
        return self * _k(o).inv()

    def inv(self):
        """Inverso: resuelve M·f = e_1 donde M es la matriz de mult. por self."""
        cols = [self * b for b in (K3(1), K3(0, 1), K3(0, 0, 1))]
        # matriz 3×3 (filas = coordenadas, columnas = self·y^k)
        M = [[cols[j].t[i] for j in range(3)] for i in range(3)]
        rhs = [F(1), F(0), F(0)]
        # eliminación gaussiana exacta
        for col in range(3):
            piv = next(r for r in range(col, 3) if M[r][col] != 0)
            M[col], M[piv] = M[piv], M[col]
            rhs[col], rhs[piv] = rhs[piv], rhs[col]
            pv = M[col][col]
            M[col] = [x / pv for x in M[col]]
            rhs[col] /= pv
            for r in range(3):
                if r != col and M[r][col] != 0:
                    f = M[r][col]
                    M[r] = [M[r][k] - f * M[col][k] for k in range(3)]
                    rhs[r] -= f * rhs[col]
        return K3(rhs[0], rhs[1], rhs[2])

    def __eq__(self, o):
        return self.t == _k(o).t

    def __hash__(self):
        return hash(self.t)

    def is_zero(self):
        return self.t == (F(0), F(0), F(0))

    def __float__(self):
        yf = 2 * math.cos(math.pi / 7)
        return float(self.t[0]) + float(self.t[1]) * yf + float(self.t[2]) * yf * yf

    def __repr__(self):
        return f"({self.t[0]} + {self.t[1]}·y + {self.t[2]}·y²)"


def _k(x):
    return x if isinstance(x, K3) else K3(x)


# ---- signo exacto: aislamiento racional de y = 2cos(π/7) ∈ (9/5, 19/10).
# p(9/5) < 0 < p(19/10) y p'(x) = 3x²−2x−2 > 0 en [9/5,19/10] ⇒ raíz única ahí;
# 2cos(π/7) ≈ 1.8019 es esa raíz (identidad trigonométrica clásica; además la
# Parte 3 la verifica con sympy.minimal_polynomial de forma independiente).
_Y_LO, _Y_HI = F(9, 5), F(19, 10)
assert p_eval(_Y_LO) < 0 < p_eval(_Y_HI)
assert 3 * _Y_LO * _Y_LO - 2 * _Y_LO - 2 > 0  # p' > 0 en el extremo izquierdo


def _refine():
    global _Y_LO, _Y_HI
    mid = (_Y_LO + _Y_HI) / 2
    pm = p_eval(mid)
    if pm < 0:
        _Y_LO = mid
    elif pm > 0:
        _Y_HI = mid
    else:  # y sería racional — imposible (p irreducible)
        raise ArithmeticError("p(mid) = 0 con mid racional: imposible")


def _ival(s, lohi):
    lo, hi = lohi
    return (s * lo, s * hi) if s >= 0 else (s * hi, s * lo)


def sign(e):
    """Signo exacto de e ∈ K (−1, 0, +1). Sin flotantes."""
    e = _k(e)
    if e.is_zero():
        return 0
    a, b, c = e.t
    for _ in range(400):
        ylo, yhi = _Y_LO, _Y_HI
        y2 = (ylo * ylo, yhi * yhi)  # y > 0
        blo, bhi = _ival(b, (ylo, yhi))
        clo, chi = _ival(c, y2)
        lo, hi = a + blo + clo, a + bhi + chi
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        _refine()
    raise ArithmeticError(f"signo no resuelto tras 400 refinamientos: {e}")


def lt(a, b):
    return sign(_k(a) - b) < 0


# ---------------------------------------------- tablas z[m] = 2cos(mπ/7), S[m]
# Identidades textbook: 2cos((m+1)θ) = 2cosθ·2cos(mθ) − 2cos((m−1)θ), ídem sen.
Y = K3(0, 1)
Z = [K3(2), Y]
S = [K3(0), K3(1)]  # S[m] = sin(mπ/7)/sin(π/7) (Chebyshev U_{m−1})
for m in range(1, 14):
    Z.append(Y * Z[m] - Z[m - 1])
    S.append(Y * S[m] - S[m - 1])

# autoconsistencia exacta de las tablas
assert Z[7] == K3(-2) and Z[14] == K3(2)
assert S[7].is_zero() and S[14].is_zero()
for m in range(8):
    assert Z[14 - m] == Z[m]          # cos(2π − x) = cos x
    assert S[14 - m] == -S[m]         # sin(2π − x) = −sin x
    if m <= 6:
        assert Z[m + 7] == -Z[m] if m + 7 <= 14 else True

# sanidad flotante (NO criterio, solo detección de bugs groseros)
for m in range(15):
    assert abs(float(Z[m]) - 2 * math.cos(m * math.pi / 7)) < 1e-9
    assert abs(float(S[m]) - (math.sin(m * math.pi / 7) / math.sin(math.pi / 7))) < 1e-9

# distancias² de R7 (circunradio 1): D_s = 2 − z[2s]
D = {s: K3(2) - Z[2 * s] for s in (1, 2, 3)}
assert sign(D[1]) > 0 and lt(D[1], D[2]) and lt(D[2], D[3])


# =============================================================== PARTE 0: R6⁺
def parte0():
    print("=" * 74)
    print("PARTE 0 — base R6⁺ (hexágono regular + centro): muere por conteo puro")
    print("=" * 74)
    hexc = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1), (0, 0)]
    mult = {}
    for (a1, b1), (a2, b2) in combinations(hexc, 2):
        da, db = a1 - a2, b1 - b2
        n = da * da + da * db + db * db  # norma de Loeschian (retícula triangular)
        mult[n] = mult.get(n, 0) + 1
    keys = sorted(mult, reverse=True)
    prof = [mult[k] for k in keys]
    assert keys == [4, 3, 1] and prof == [3, 6, 12] and sum(prof) == 21
    print(f"  perfil exacto de R6⁺ por d² decreciente {keys}: {tuple(prof)}")
    req = [9 - m for m in prof]
    print(f"  grados requeridos de v: 9 − m_i = {req}  (Σ debería ser 6)")
    assert min(req) < 0
    print("  ⇒ la clase d²=1 tiene m=12 > 9: v debería aportar −3 aristas.")
    print("  ⇒ R6⁺ IMPOSIBLE como base — descartada por conteo, sin geometría.\n")

    # de paso: perfil (7,7,7) de R7 por órbitas (enteros puros)
    orb = {}
    for i, j in combinations(range(7), 2):
        dd = min((i - j) % 7, (j - i) % 7)
        orb[dd] = orb.get(dd, 0) + 1
    assert orb == {1: 7, 2: 7, 3: 7}
    print("  base R7: perfil (7,7,7) verificado por órbitas {i,i+s mod 7}, s=1,2,3")
    print("  (cuerdas 2sin(sπ/7) estrictamente crecientes: D1<D2<D3 ya verificado")
    print("   exactamente en K).  Contabilidad: a_i = 9−7 = 2 por clase, Σ=6 ✓,")
    print("   a_2 = 2 ≥ 2 cumple Lema 2(d).  ⇒ v aporta EXACTAMENTE 2 aristas por")
    print("   clase + 1 distancia nueva x > D3 (diámetro nuevo, multiplicidad 1).\n")


# ==================================== PARTE 1: enumeración por mediatrices
def pair_partitions(elems):
    """Todas las particiones de elems (lista par) en pares no ordenados."""
    if not elems:
        yield []
        return
    a = elems[0]
    for i in range(1, len(elems)):
        b = elems[i]
        rest = elems[1:i] + elems[i + 1:]
        for sub in pair_partitions(rest):
            yield [(a, b)] + sub


def parte1():
    print("=" * 74)
    print("PARTE 1 — enumeración COMPLETA por mediatrices (base R7)")
    print("=" * 74)
    print("""  Lema: si |vP|=|vQ| entonces v ∈ mediatriz(PQ), que pasa por el
  circuncentro O (P,Q en la circunferencia unidad).  v tiene 2 vértices por
  clase ⇒ 3 mediatrices por O que contienen a v ⇒ v=O o una sola recta ℓ∋O.
  · v=O: las 7 distancias serían iguales (=1): patrón 2/2/2/1 imposible. ✗
  · v≠O: mediatriz del par {i,j} = recta por O con ángulo π(i+j)/7 (mod π)
    ⇒ los tres pares tienen sumas i+j congruentes mod 7.""")
    # enumeración bruta de las 105 particiones y filtro por sumas ≡ mod 7
    valid = []
    for w in range(7):
        rest = [x for x in range(7) if x != w]
        for pp in pair_partitions(rest):
            sums = [(a + b) % 7 for a, b in pp]
            if sums[0] == sums[1] == sums[2]:
                valid.append((w, pp))
    print(f"\n  particiones de Z7 en 3 pares+singleton: 105; con sumas ≡ mod 7: "
          f"{len(valid)}")
    assert len(valid) == 7
    for w, pp in valid:
        # verificación: son exactamente los pares espejo {w±r} (eje por V_w y O)
        expect = {frozenset(((w + r) % 7, (w - r) % 7)) for r in (1, 2, 3)}
        assert {frozenset(p) for p in pp} == expect
    print("  = exactamente los 3 pares espejo {w±1},{w±2},{w±3} por cada w:")
    print("    ℓ es forzosamente un EJE DE SIMETRÍA de R7 (el que pasa por V_w).\n")

    results = []       # (w, desc, verdict)
    survivors = []
    degenerate = 0
    for w, pp in sorted(valid):
        # ordenar pares por su clase de gap r (solo para un log estable)
        pp = sorted(pp, key=lambda pr: min((pr[0] - pr[1]) % 7, (pr[1] - pr[0]) % 7))
        sigma = pp[0][0] + pp[0][1]  # suma ENTERA del primer par (fija la recta)
        A = []
        for (p, q) in pp:
            a1 = Z[(2 * p - sigma) % 14]
            a2 = Z[(2 * q - sigma) % 14]
            assert a1 == a2  # ambos miembros del par: mismo coseno respecto a ℓ
            A.append(a1)
        Aw = Z[(2 * w - sigma) % 14]
        # los tres A son distintos (|A_r| = |2cos(rπ/7)| distintos) — verificar:
        assert not (A[0] - A[1]).is_zero() and not (A[0] - A[2]).is_zero() \
            and not (A[1] - A[2]).is_zero()
        for perm in permutations((1, 2, 3)):
            Da = [D[perm[0]], D[perm[1]], D[perm[2]]]
            # eq_m : t² − A_m t + 1 = Da_m ;  eq0−eq1 ⇒ t único:
            t = (Da[0] - Da[1]) / (A[1] - A[0])
            r0 = t * t - A[0] * t + 1 - Da[0]
            r2 = t * t - A[2] * t + 1 - Da[2]
            desc = (f"w={w} pares {pp} ↦ (D{perm[0]},D{perm[1]},D{perm[2]}) "
                    f"t≈{float(t):+.6f}")
            if not r0.is_zero():
                results.append((desc, f"DESCARTE: eq par1 falla, residuo={r0}"))
                continue
            if not r2.is_zero():
                results.append((desc, f"DESCARTE: eq par3 falla, residuo={r2}"))
                continue
            x = t * t - Aw * t + 1
            if x.is_zero():
                degenerate += 1
                results.append((desc, "DESCARTE: x=0 ⇒ v=V_w (degenerado, v∈R7)"))
                continue
            if sign(x - D[3]) > 0:
                survivors.append((desc, x))
                results.append((desc, f"*** SOBREVIVIENTE ***  x = {x}"))
            else:
                results.append((desc, f"DESCARTE: 0<x≤D3 (x={x}) — ¡esto violaría "
                                      "Hopf–Pannwitz, investigar!"))
    for desc, verdict in results:
        print(f"  {desc}\n      → {verdict}")
    print(f"\n  casos analizados: {len(results)} (= 7 ejes × 6 asignaciones)")
    print(f"  degenerados v=V_w (control positivo esperado: 7): {degenerate}")
    assert len(results) == 42
    assert degenerate == 7, "el control positivo v=V_w no apareció 7 veces"
    print(f"  SOBREVIVIENTES PARTE 1: {len(survivors)}\n")
    return survivors


# ================================ PARTE 2: intersecciones de circunferencias
def q_is_zero(alpha, beta, Delta, sD):
    """¿α + β√Δ = 0?  (Δ ≥ 0 en K, sD = sign(Δ))."""
    if sD == 0:
        return alpha.is_zero()
    if alpha.is_zero() and beta.is_zero():
        return True
    sa, sb = sign(alpha), sign(beta)
    if sa == 0 or sb == 0 or sa == sb:
        return False
    return (alpha * alpha - beta * beta * Delta).is_zero()


def q_sign(alpha, beta, Delta, sD):
    """Signo exacto de α + β√Δ (Δ ≥ 0 en K, sD = sign(Δ))."""
    if sD == 0 or beta.is_zero():
        return sign(alpha)
    sa, sb = sign(alpha), sign(beta)
    if sa == 0:
        return sb
    if sa == sb:
        return sa
    return sa * sign(alpha * alpha - beta * beta * Delta)


def parte2():
    print("=" * 74)
    print("PARTE 2 — fuerza bruta exacta: v ∈ circ(V_i,√Ra) ∩ circ(V_j,√Rb)")
    print("=" * 74)
    print("""  Completitud: todo v válido tiene ≥2 restricciones de distancia vieja con
  centros distintos ⇒ aparece en esta lista.  Marco rotado por par {i,j}:
  V_j→(cg,sg), V_i→(cg,−sg), g=j−i, cg=cos(gπ/7), sg=sin(gπ/7);
  y_v·sg=(Ra−Rb)/4 ∈ K, Δ = Ra−(y_v+sg)² ∈ K, x_v = cg ± √Δ.
  Cada distancia² a V_m = p ± q√Δ con p,q ∈ K (los senos entran solo por
  cocientes S[m]/S[g] ∈ K y por sg² = 1−cg² ∈ K).  Sin flotantes.\n""")
    reasons = {}
    passers = []   # (i,j,Ra_idx,Rb_idx,eps, vértice_far) pasan igualdades
    survivors = []
    ncand = 0
    for i, j in combinations(range(7), 2):
        g = j - i
        cg = Z[g] * F(1, 2)
        sg2 = K3(1) - cg * cg
        for ra in (1, 2, 3):
            for rb in (1, 2, 3):
                Ra, Rb = D[ra], D[rb]
                E = (Ra - Rb) * F(1, 4)          # = y_v·sg  ∈ K
                yv2 = E * E / sg2                # = y_v²    ∈ K
                Delta = Ra - (yv2 + 2 * E + sg2)  # ∈ K
                sD = sign(Delta)
                if sD < 0:
                    reasons["Δ<0: circunferencias sin intersección real"] = \
                        reasons.get("Δ<0: circunferencias sin intersección real", 0) + 1
                    continue
                for eps in ((0,) if sD == 0 else (1, -1)):
                    ncand += 1
                    counts = {1: 0, 2: 0, 3: 0}
                    others = []
                    for m in range(7):
                        u = (2 * m - i - j) % 14
                        cm = Z[u] * F(1, 2)
                        rho = S[u] / S[g]
                        p = (cg * cg + Delta - 2 * cm * cg + cm * cm
                             + yv2 - 2 * E * rho + rho * rho * sg2)
                        q = _k(2 * eps) * (cg - cm)
                        if m == i:
                            assert q.is_zero() and p == Ra  # autochequeo
                        if m == j:
                            assert q.is_zero() and p == Rb  # autochequeo
                        hit = None
                        for s in (1, 2, 3):
                            if q_is_zero(p - D[s], q, Delta, sD):
                                hit = s
                                break
                        if hit:
                            counts[hit] += 1
                        else:
                            others.append((m, p, q))
                    if counts == {1: 2, 2: 2, 3: 2} and len(others) == 1:
                        m, p, q = others[0]
                        if q_is_zero(p, q, Delta, sD):
                            passers.append((i, j, ra, rb, eps, m, "x=0 (v=V_m)"))
                            key = "pasa igualdades pero x=0 ⇒ v=V_m degenerado"
                            reasons[key] = reasons.get(key, 0) + 1
                        elif q_sign(p - D[3], q, Delta, sD) > 0:
                            survivors.append((i, j, ra, rb, eps, m))
                            reasons["SOBREVIVIENTE"] = reasons.get("SOBREVIVIENTE", 0) + 1
                        else:
                            passers.append((i, j, ra, rb, eps, m, "0<x≤D3 ¡¡HP!!"))
                            key = "pasa igualdades con 0<x≤D3 (¡violaría H-P!)"
                            reasons[key] = reasons.get(key, 0) + 1
                    else:
                        sig = (counts[1], counts[2], counts[3], len(others))
                        key = f"multiconjunto {sig} ≠ (2,2,2)+1"
                        reasons[key] = reasons.get(key, 0) + 1
    print(f"  pares de circunferencias: 21×9 = 189; candidatos v reales: {ncand}")
    print("  razones de descarte (exactas, agregadas):")
    for k in sorted(reasons):
        print(f"    {reasons[k]:4d} × {k}")
    deg = [p for p in passers if p[6].startswith("x=0")]
    far = sorted({p[5] for p in deg})
    print(f"\n  candidatos que pasan las igualdades 2/2/2: {len(passers)} — todos "
          f"con x=0 ⇒ v = V_m (el punto degenerado v∈R7)")
    print(f"  vértices V_m recuperados como degenerados: {far} (control positivo)")
    assert len(deg) == len(passers), "hay passer no degenerado sin ser sobreviviente"
    assert far == list(range(7)), "control positivo incompleto"
    # cada V_w debe aparecer C(6,2)=15 veces (una por par {i,j} ⊂ Z7∖{w})
    from collections import Counter
    cnt = Counter(p[5] for p in deg)
    assert all(cnt[w] == 15 for w in range(7)), cnt
    print("  cada V_w aparece exactamente 15 = C(6,2) veces ✓ (consistencia)")
    print(f"  SOBREVIVIENTES PARTE 2: {len(survivors)}\n")
    return survivors


# ================================= PARTE 3: verificación cruzada con sympy
def parte3():
    try:
        import sympy
    except ImportError:
        print("PARTE 3 — sympy no disponible: capa de verificación cruzada omitida")
        print("  (las Partes 1-2 son exactas por sí mismas; sympy es redundancia)\n")
        return None
    from sympy import cos, pi, Symbol, minimal_polynomial, sin, QQ, Rational
    print("=" * 74)
    print(f"PARTE 3 — verificación cruzada INDEPENDIENTE con sympy {sympy.__version__}")
    print("=" * 74)
    x = Symbol("x")
    y_expr = 2 * cos(pi / 7)
    mp = minimal_polynomial(y_expr, x)
    assert mp == x**3 - x**2 - 2 * x + 1, mp
    print("  ✔ minimal_polynomial(2cos(π/7)) = x³−x²−2x+1 (independiente)")

    def as_expr(e):
        a, b, c = e.t
        return Rational(a) + Rational(b) * y_expr + Rational(c) * y_expr**2

    # tablas Z y S contra las funciones trig de sympy (prueba exacta: minpoly=x)
    for m in range(15):
        assert minimal_polynomial(as_expr(Z[m]) - 2 * cos(m * pi / 7), x) == x
        assert minimal_polynomial(
            as_expr(S[m]) * sin(pi / 7) - sin(m * pi / 7), x) == x
    print("  ✔ tablas z[m]=2cos(mπ/7) y S[m]=sin(mπ/7)/sin(π/7), m=0..14 (exacto)")
    for s in (1, 2, 3):
        assert minimal_polynomial(as_expr(D[s]) - 4 * sin(s * pi / 7) ** 2, x) == x
    print("  ✔ D_s = 4sin²(sπ/7), s=1,2,3 (exacto)")

    # re-corrida de la Parte 1 en el cuerpo algebraico de sympy (independiente
    # de la aritmética K3: conversiones directas desde 2cos(mπ/7))
    KK = QQ.algebraic_field(2 * cos(pi / 7))
    zz = [KK.from_sympy(2 * cos(m * pi / 7)) for m in range(15)]
    DD = {s: KK.from_sympy(4 * sin(s * pi / 7) ** 2) for s in (1, 2, 3)}
    n_deg = n_eqfail = 0
    surv = []
    for w in range(7):
        pairs = [((w + r) % 7, (w - r) % 7) for r in (1, 2, 3)]
        sigma = pairs[0][0] + pairs[0][1]
        A = [zz[(2 * p - sigma) % 14] for p, _ in pairs]
        for p_, q_ in pairs:
            assert zz[(2 * p_ - sigma) % 14] == zz[(2 * q_ - sigma) % 14]
        Aw = zz[(2 * w - sigma) % 14]
        for perm in permutations((1, 2, 3)):
            Da = [DD[perm[0]], DD[perm[1]], DD[perm[2]]]
            t = (Da[0] - Da[1]) / (A[1] - A[0])
            one = KK.one
            r0 = t * t - A[0] * t + one - Da[0]
            r2 = t * t - A[2] * t + one - Da[2]
            if r0 != KK.zero or r2 != KK.zero:
                n_eqfail += 1
                continue
            xv = t * t - Aw * t + one
            if xv == KK.zero:
                n_deg += 1
            else:
                surv.append((w, perm, xv))
    print(f"  ✔ re-corrida Parte 1 en QQ.algebraic_field: 42 casos → "
          f"{n_eqfail} fallan igualdades, {n_deg} degenerados (v=V_w), "
          f"{len(surv)} pasan con x≠0")
    assert n_deg == 7 and n_eqfail == 35 and not surv, (n_eqfail, n_deg, surv)
    print("  ✔ VEREDICTO IDÉNTICO al de la aritmética K3 hecha a mano\n")
    return True


def main():
    parte0()
    s1 = parte1()
    s2 = parte2()
    parte3()
    print("=" * 74)
    if s1 or s2:
        print("¡¡¡ ALERTA MÁXIMA: HAY CANDIDATO SOBREVIVIENTE — POSIBLE")
        print("    CONTRAEJEMPLO DE ERDŐS #132 EN n=8 — VERIFICAR DIEZ VECES !!!")
        for s in s1 + s2:
            print("   ", s)
        sys.exit(2)
    print("VEREDICTO: NINGÚN punto v extiende R7 (ni R6⁺, muerta por conteo) al")
    print("perfil (1,9,9,9).  Las dos enumeraciones exactas e independientes")
    print("(mediatrices: 42 casos; circunferencias: todos los pares centro/radio)")
    print("coinciden: los únicos candidatos que pasan las igualdades son los 7")
    print("puntos degenerados v=V_w (v ∈ R7).  ⇒ n=8 CERRADO por Ruta B,")
    print("independiente de Shinohara 2008.")


if __name__ == "__main__":
    main()
