#!/usr/bin/env python3
"""Extracción de la Figura 2 de Wei EJC 2012 #P38 (página 4, 600 dpi).

Paso 1: componentes conexas sobre la imagen binaria ORIGINAL: cada subfigura
        (puntos + aristas dibujadas) es una única componente grande; las
        letras 'a'..'q' son componentes chicas -> se filtran por área.
Paso 2: dentro de cada subfigura, erosión 3x3 ×3 (borra líneas finas,
        sobreviven los discos) -> componentes -> centroides de los dots.
Paso 3: ajuste de retícula triangular (filas horizontales) -> coordenadas
        (a,b) exactas, con verificación de residuos < 0.25 del paso.
Paso 4: perfil de distancias² de Loeschian y chequeo de 5 distancias.

La subfigura 'q' (doble R5) NO es de retícula: se reporta el fallo del ajuste
y sus centroides crudos para análisis aparte.
"""
import numpy as np
from PIL import Image
import json, sys
from collections import deque

im = Image.open('wei600-04.png').convert('L')
A = np.array(im)
Y0, X0 = 1000, 400
region = A[Y0:2550, X0:5100]
B = region < 128
H, W = B.shape

def components(M):
    visited = np.zeros_like(M, dtype=bool)
    comps = []
    ys, xs = np.nonzero(M)
    for y0, x0 in zip(ys.tolist(), xs.tolist()):
        if visited[y0, x0]:
            continue
        q = deque([(y0, x0)])
        visited[y0, x0] = True
        pix = []
        while q:
            y, x = q.popleft()
            pix.append((y, x))
            for dy in (-1, 0, 1):
                for dx in (-1, 0, 1):
                    yy, xx = y + dy, x + dx
                    if 0 <= yy < M.shape[0] and 0 <= xx < M.shape[1] and M[yy, xx] and not visited[yy, xx]:
                        visited[yy, xx] = True
                        q.append((yy, xx))
        comps.append(pix)
    return comps

def erode(M, k):
    out = M.copy()
    for _ in range(k):
        m = out.copy()
        for dy in (-1, 0, 1):
            for dx in (-1, 0, 1):
                m &= np.roll(np.roll(out, dy, 0), dx, 1)
        out = m
    return out

comps = components(B)
big = [c for c in comps if len(c) > 3000]  # subfiguras; letras ~ cientos de px
print(f"componentes totales: {len(comps)}; grandes (subfiguras): {len(big)}", file=sys.stderr)

# ordenar por (banda de fila, x) usando el centroide del bbox
def bbox(c):
    ys_ = [p[0] for p in c]; xs_ = [p[1] for p in c]
    return min(ys_), max(ys_), min(xs_), max(xs_)

info = []
for c in big:
    y0, y1, x0, x1 = bbox(c)
    info.append((c, y0, y1, x0, x1))

# bandas de fila: agrupar por solapamiento vertical con tolerancia
info.sort(key=lambda t: t[1])
rows = []
for item in info:
    placed = False
    for r in rows:
        # misma fila si el rango y solapa en más del 40% de la altura
        oy = min(item[2], r[0][2]) - max(item[1], r[0][1])
        if oy > 0.4 * min(item[2] - item[1], r[0][2] - r[0][1]):
            r.append(item)
            placed = True
            break
    if not placed:
        rows.append([item])
rows.sort(key=lambda r: min(i[1] for i in r))
ordered = []
for r in rows:
    r.sort(key=lambda t: t[3])
    ordered.extend(r)
print(f"filas: {[len(r) for r in rows]}", file=sys.stderr)

LETTERS = list("abcdefghijklmnopq")

def fit_lattice(P, dmin):
    ys = sorted(p[1] for p in P)
    rows_ = []
    for y in ys:
        for r in rows_:
            if abs(y - r[0] / r[1]) < dmin / 3:
                r[0] += y; r[1] += 1
                break
        else:
            rows_.append([y, 1])
    vstep = dmin * np.sqrt(3) / 2
    ybot = max(r[0] / r[1] for r in rows_)
    coords = []
    for x, y in P:
        bf = (ybot - y) / vstep
        b = round(bf)
        if abs(bf - b) > 0.25:
            return None, f"fila no entera: {bf:.2f}"
        coords.append((x, y, b))
    x0 = min(x - (b * dmin / 2) for x, y, b in coords)
    out = []
    for x, y, b in coords:
        af = (x - x0) / dmin - b / 2
        a = round(af)
        if abs(af - a) > 0.25:
            return None, f"columna no entera: {af:.2f} (b={b})"
        out.append((int(a), int(b)))
    return out, None

def loesch(u, v):
    x = u[0] - v[0]; y = u[1] - v[1]
    return x * x + x * y + y * y

results = []
for fi, (c, y0, y1, x0, x1) in enumerate(ordered):
    label = LETTERS[fi] if fi < len(LETTERS) else f"extra{fi}"
    mask = np.zeros((y1 - y0 + 3, x1 - x0 + 3), dtype=bool)
    for (y, x) in c:
        mask[y - y0 + 1, x - x0 + 1] = True
    E = erode(mask, 3)
    dots = []
    for pix in components(E):
        n = len(pix)
        ys_ = [p[0] for p in pix]; xs_ = [p[1] for p in pix]
        h = max(ys_) - min(ys_) + 1
        w = max(xs_) - min(xs_) + 1
        if 20 <= n <= 400 and h <= 30 and w <= 30 and n / (h * w) > 0.5 and 0.5 <= h / w <= 2.0:
            dots.append((sum(xs_) / n + x0 - 1, sum(ys_) / n + y0 - 1))
    entry = {"figure": label, "n_dots": len(dots),
             "bbox": [int(x0 + X0), int(y0 + Y0), int(x1 + X0), int(y1 + Y0)]}
    if len(dots) >= 5:
        dmin = min(np.hypot(dots[i][0] - dots[j][0], dots[i][1] - dots[j][1])
                   for i in range(len(dots)) for j in range(i + 1, len(dots)))
        entry["dmin_px"] = round(dmin, 1)
        coords, err = fit_lattice(dots, dmin)
        if coords is None:
            entry["lattice_fit"] = "FALLO: " + err
            entry["raw_px"] = [[round(x, 1), round(y, 1)] for x, y in dots]
        else:
            sq = {}
            for i in range(len(coords)):
                for j in range(i + 1, len(coords)):
                    d = loesch(coords[i], coords[j])
                    sq[d] = sq.get(d, 0) + 1
            entry["lattice_coords"] = sorted(coords)
            entry["sqdist_profile"] = sorted(sq.items())
            entry["n_distinct"] = len(sq)
            # verificación cruzada píxeles vs retícula: máx error relativo
            errs = []
            for i in range(len(coords)):
                for j in range(i + 1, len(coords)):
                    dpx = np.hypot(dots[i][0] - dots[j][0], dots[i][1] - dots[j][1])
                    dth = dmin * np.sqrt(loesch(coords[i], coords[j]))
                    errs.append(abs(dpx - dth) / dth)
            entry["max_rel_err_px"] = round(max(errs), 3)
    results.append(entry)

print(json.dumps(results, indent=1))
