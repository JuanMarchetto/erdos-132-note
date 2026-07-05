# covering — harness exacto para Erdős #708

Rol en el plan: motor exacto para calcular `min|B|` del problema interno de
los cubrimientos de productos (Erdős–Surányi 1959), base de (1) la búsqueda
adversarial de instancias duras y (2) los primeros valores nuevos g(4), g(5)
desde 1959. Aguas abajo se le montará el encoding pseudo-Boolean a
RoundingSat con certificados VeriPB (todavía NO: sin dependencias de SAT).

## Problema interno (inequívoco)

Dado un multiconjunto `A` de enteros `>= 2` y un intervalo
`I = {start, ..., start + max(A) - 1}`, hallar el mínimo `|B|`, `B ⊆ I`,
con `prod(A) | prod(B)`. Equivalente en valuaciones: para cada primo `p`
que divide a `prod(A)`, `Σ_{b∈B} v_p(b) >= v_p(prod(A))`.

## Módulos

- `valuation` — `v_p(m)` para todo `m ∈ [start, start+len)` **sin
  factorizar**: por cada potencia `p^k`, una división (`start mod p^k`) y
  un barrido con paso `p^k`. Offsets hasta `u128`. `v_p_naive` queda como
  referencia independiente para los tests.
- `instance` — `(A, start)`, vector objetivo `p → v_p(prod(A))`
  (factorización trivial solo de los elementos de `A`, que son chicos), y
  chequeo `covers` independiente del solver.
- `solver` — branch-and-bound exacto sobre vectores de valuación
  **saturados en el objetivo**. Podas: factibilidad de sufijo, cota
  inferior `max_p ceil(rem_p / max_aporte_p)` y **dominancia en forma
  sana**: no se eliminan candidatos dominados a priori (con
  multiplicidades puede hacer falta un elemento Y su dominador: target
  `v_2=3` con vectores `(1)` y `(2)`); lo que sí es sano es no INCLUIR un
  elemento si ya se EXCLUYÓ otro que lo domina componente a componente
  (argumento de swap). `brute_force_min_cover` es el oráculo de test.
- `provisional` — **PROVISIONAL**: capa hacia g(n). La semántica exacta de
  g(n) (cuantificadores sobre A e I, conjunto vs multiconjunto) está en
  verificación paralela — ver `/home/marche/erdos/708/math/definition.md`.
  Solo expone la agregación inequívoca "peor `min|B|` sobre offsets con A
  fijo". NO afirmar valores de g(n) desde acá.

## Tests

`cargo test -p covering` — valuaciones contra naive (barrido exhaustivo en
rangos chicos + potencias de primos + offsets ~2^100), solver contra fuerza
bruta (9 familias × 40 offsets), instancias a mano, infactibilidad.
