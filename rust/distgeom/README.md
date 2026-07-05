# distgeom — aritmética exacta de distancias para Erdős #132

Rol en el plan: base exacta para (1) computar vectores de multiplicidades
de distancias² de configuraciones candidatas (la reducción por conteo deja
perfiles rígidos tipo `{1,9,9,9}`), y (2) el "descenso por arista-diámetro":
decidir por álgebra exacta de intersecciones de círculos si un few-distance
set conocido se extiende a un contraejemplo. Sin flotantes: toda igualdad
de distancias es una igualdad exacta en `Q(√d)`.

## Módulos

- `quadext` — `QuadExt = a + b·√d` con `a, b ∈ Q` exactos (`BigRational`)
  y `d ∈ Z≥0` (`BigInt`). Suma/resta/producto, signo exacto (comparando
  `a²` vs `b²d`), normalización (radicando cuadrado perfecto se pliega a
  racional; los racionales operan como comodín con cualquier `Q(√d)`).
  Radicandos incompatibles → panic. Nota: la igualdad es estructural;
  construir con `d` libre de cuadrados para comparar entre orígenes
  distintos.
- `point` — puntos con coordenadas en `Q(√d)`, dimensión arbitraria;
  `sqdist` exacta.
- `multiset` — multiset de distancias² y vector de multiplicidades, desde
  puntos o desde una matriz simétrica de distancias² (valida simetría,
  diagonal nula y puntos distintos).
- `regular` — pentágono regular por su matriz exacta de distancias² en
  `Q(√5)` (lado² `(5-√5)/2`, diagonal² `(5+√5)/2`, circunradio 1). Va por
  matriz porque NO existe embedding plano con coordenadas en `Q(√5)`:
  el área `(1/4)√(25+10√5) ∉ Q(√5)` y el área es polinomial en
  coordenadas 2D.
- `circle` — stub del enumerador círculo-círculo: centros y radios²
  racionales → `SameCircle` / `ConcentricDistinct` / `Empty{Δ<0}`
  (certificado exacto) / `Tangent` (punto racional) / `TwoPoints`
  (coordenadas en `Q(√(num(Δ)·den(Δ)))`, conjugadas).

## Tests

`cargo test -p distgeom` — triángulo equilátero (1 distancia, mult. 3),
cuadrado unitario (vector (4,2)), pentágono regular (vector (5,5)),
colineales, aritmética y signos en `Q(√d)`, intersecciones tangente /
dos puntos (verificando que satisfacen ambas ecuaciones exactamente) /
vacías con certificado / concéntricas.
