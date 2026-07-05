# fewdist — Fase C de Erdős #132: enumeración + poda algebraica (pasos 1–2)

Crate del pipeline de clasificación exacta de E₁₁(5) (documento de diseño:
`132/math/phase-c-design.md`). Implementados el **paso 1** (§2.9, etapa
**E1**: enumeración isomorph-free de *candidate Gram matrices* =
edge-colorings de Kₙ en ≤ s clases módulo `Sₙ × S_s`, estilo
Szöllősi–Östergård EJC 2020, con filtros combinatorios §1.1 inline) y el
**paso 2** (§2.5: herencia **E2**, filtro algebraico **E3** de
Cayley–Menger con B&B de intervalos y certificados, mini-nauty, corrida
persistente/reanudable, gate R1).

Regla del workspace: aritmética 100% exacta, sin flotantes en ningún camino
de decisión; TDD estricto; nada público sin compuerta humana. Regla del
filtro E3: el B&B puede dejar pasar de más (sound), NUNCA descartar de
menos — descarte solo con certificado de infactibilidad verificable.

## Módulos

| módulo | rol (ref. diseño) |
|---|---|
| `colorgraph` | representación del coloring: vec lex `[G₂₁, G₃₁, G₃₂, …]` + máscaras de adyacencia por color (§2.1) |
| `canon` | canonicidad lex-min bajo `Sₙ × S_s` con recoloreo por primera aparición — fuerza bruta n! (REFERENCIA §2.3) **+ mini-nauty**: backtracking sobre el árbol de empates lex, forma canónica por mejora iterada con cota greedy (paso 2; V1: coincide con la referencia en todos los casos testeados, exhaustivo n=4 crudo + candidatos muestreados n≤6 + borraduras) |
| `orderly` | orderly generation nivel a nivel (invariante probado en el doc); `children_with` acepta el test de canonicidad enchufable; rayon opt-in (feature `parallel`) |
| `filters` | K₄-free, K₂,₃-free, concíclico (§1.1) + **anti-mellizos** (paso 2: filas de color idénticas fuerzan n−2 puntos colineales ⇒ ≥ n−3 distancias; podable si n ≥ s+4 — mata sombras de coincidencia que el CM cerrado no puede refutar; no entra en la cadena de regresión A.2) |
| `known` | E₈(4) (15 clases), E₉(4) (4) y **E₇(3) = {R₇, R₆⁺}** (verdad de V3) derivados de coordenadas exactas — soundness (V2/V3) |
| `cm` | polinomios de Cayley–Menger por coloring (§2.5): CM₃ ≥ 0 (Herón, cuadráticos), CM₄ = 0 (cúbicos) + opcionales CM₅/CM₆ = 0 (`CmStrength`); dispersos, coeficientes `i64` exactos, deduplicados; derivadas exactas para la forma de valor medio |
| `dyadic` | diádicos `m·2^e` (BigInt) + intervalos exactos con redondeo hacia afuera OPCIONAL — la aritmética de REFERENCIA del verificador de certificados |
| `bnb` | **E3**: B&B sobre el simplex proyectivo `{y ≥ 0, Σy = 1}`; poda por extensión natural + **forma de valor medio** (`P(m) + ∇P(caja)·(caja−m)`, error O(w²) — el que hace converger la búsqueda); búsqueda rápida en enteros escalados `i128` (exacta, guarda anti-overflow por grado) NO confiada + **verificador independiente en diádicos BigInt** (la pieza confiable); certificados = árbol de cajas con la restricción violada por hoja, serializables y re-chequeables |
| `inherit` | **E2** (S–Ö Lemma 7): las n borraduras de vértice canonizadas ∈ hash del nivel anterior sobreviviente — transfiere la poda algebraica del nivel previo, corre ANTES que el B&B |
| `sha256` | SHA-256 propio (FIPS 180-4, vectores NIST) para los hashes por nivel de V9 |
| `run` | pipeline por nivel (E1→E2→E3) + persistencia reanudable: `levels/level_NN.bin` (payload + SHA-256 embebido) + `.meta.json` + marker `.done` atómico; certificados CM opcionales por nivel; determinismo V9 (1 thread ≡ N threads, hash por nivel) |
| `bin/e11_run` | corrida persistente/reanudable por niveles (setsid + nice 19 + ≤ 12 threads, ver abajo) |
| `bin/gate_r1` | medición del gate R1 (costo real de E3 sobre el nivel 6 filtrado completo) |
| `bin/verify_certs` | re-chequeo de un `level_NN.cmcert.bin` completo con el verificador BigInt independiente (validado: 63/63 certificados del nivel 5 s=3 verifican) |
| `bin/probe_v3` | sonda de diagnóstico de la cadena s=3 (cajas supervivientes, razones; `--inspect`) |

## Regresión obligatoria: S–Ö Table 3

Conteos exactos de candidate graphs para `s = 5` (fila s=5 de Table 3,
validada en el microbenchmark del diseño, Apéndice A.1):

| n | 3 | 4 | 5 | 6 |
|---|---|---|---|---|
| canónicos | 3 | 24 | 956 | 370438 |
| + filtros §1.1 | 3 | 23 | 916 | 349769 |

Los casos n=3..5 corren en el `cargo test` normal. Los de **n=6 están
`#[ignore]`** (minutos en debug); correrlos SIEMPRE en release:

```bash
# tests de regresión completos (n=6 incluido + V3 completa), release:
nice -n 19 cargo test -p fewdist --release -- --ignored

# binario con timing, paralelo (presupuesto de máquina: nice 19, ≤ 12 threads):
RAYON_NUM_THREADS=12 nice -n 19 cargo run -p fewdist --release \
    --features parallel --bin regress_table3 [-- filt]
```

Verificación independiente embebida en tests (V1-lite): enumeración cruda
de `s^C(n,2)` colorings para (s=5, n=4) y (s=3, n=5); la V1 completa del
paso 2 compara mini-nauty contra la fuerza bruta (exhaustivo en n=4 crudo,
956 canónicos de n=5 + todas sus borraduras, candidatos de n=6 muestreados
de la cadena filtrada + sus borraduras, nivel 6 completo en `--ignored`).

## GATE R1 (paso 2, §4-R1): costo real de E3 sobre el nivel 6

Medido sobre los **349 769** supervivientes de la cadena filtrada s=5
(el input especificado del gate), binario `gate_r1`, config final
`cm4 + forma de valor medio, max_nodes=100k, max_depth=24`, 12 threads
nice 19 (Ryzen 9 8945HS):

Pilotos muestreados (equiespaciados, insesgados sobre el nivel):

| config | muestra | CM-killed | kept | proyección L6 post-CM | wall/1000 |
|---|---|---|---|---|---|
| NE sola, 20k nodos | 2000 | 15.4% | 84.6% | ~296k (dispararía R1) | 10 s |
| NE sola, 1.5M nodos, cm5 | 400 | 78.3% | 21.8% | ~76k | 315 s |
| **NE+MV, 100k nodos, cm4** | 1000 | **80.2%** | **19.8%** | **~69k** (IC95 ≈ 60–78k) | **46 s** |
| NE+MV, 400k nodos | 1000 | 80.2% | 19.8% | ídem (convergido) | 61 s |

(NE = extensión natural; MV = forma de valor medio.)

Corrida COMPLETA sobre los 349 769 — **NÚMEROS FINALES (2026-07-04
~05:10, summary.json)**: `cm_killed=280 031` (**80.06%**),
`kept=69 738` (por presupuesto: 7 990; por profundidad: 61 748;
**por punto factible encontrado: 0**), wall 20 862 s (~5.8 h, inflado
~2× por compartir la máquina con el escritorio, la sesión de trabajo y
un proceso zombi; normalizado ≈ 3.5–5 h). La muestra insesgada (80.2%
→ ~69k proyectados) clavó el resultado final.

Detalle importante para el paso 3: `by_point=0` significa que NINGÚN
retenido fue probado factible — los 69 738 son "indecisos dentro del
presupuesto", consistente con que las configs reales tienen coordenadas
irracionales y las sombras viven en caras del simplex. La separación
real ocurre en la certificación exacta de hojas (leafcert).

Kill-criteria del diseño (`L₆ post-E3 > 100k` o tiempo explota): **PASA**.
Referencia estructural S–Ö (s=6, con saturación de distinción en Gröbner
complejo): 537 230 → 20 229 (3.8%). Nuestro remanente extra son las
**soluciones sombra** (ver abajo) + falsos positivos de rango que solo el
álgebra exacta del paso 3 decide. Datos de la búsqueda: sin la forma de
valor medio el B&B necesitaba ~1.5M nodos/candidato para converger (~30 h
proyectadas); con ella converge en ≤ 100k nodos/candidato (~98% de los
casos decididos, el resto retenido por tope — sound).

## V3 (s=3): estado honesto del paso 2

La cadena completa E1+E2+E3 (filtros §1.1 + anti-mellizos + CM₅ + MV,
`max_nodes=100k`) da, en (e1, e2_killed, cm_killed, kept) por nivel:

```
n=3: (3, 0, 0, 3)        n=6: (782, 620, 11, 151)
n=4: (14, 0, 0, 14)      n=7: (3766, 3287, 0, 479)   ⊇ {R₇, R₆⁺} ✓
n=5: (114, 0, 63, 51)    n=8: (27017, 25872, 0, 1145)
```

- **Soundness verificada con verdad conocida:** R₇ y R₆⁺ están en el
  nivel 7 y sus prefijos canónicos sobreviven todas las etapas en todos
  los niveles (tests de `v3_pipeline_tests.rs`).
- **Los sobrevivientes extra son sombras, no bugs** (sondeo `probe_v3`
  con presupuesto ×100: cero refutaciones extra; TODAS las cajas
  supervivientes convergen pegadas a caras `y_j = 0` o diagonales
  `y_j = y_k`, p. ej. `y = (1/2, 0, 1/2)`). Son soluciones reales del
  sistema CM **cerrado**: configuraciones planas degeneradas legítimas
  (contracciones de puntos y/o fusiones de clases). Ningún filtro sound
  de condiciones cerradas puede refutarlas — solo la condición ABIERTA
  de distancias distintas y positivas las excluye. S–Ö la imponen
  saturando la distinción de valores en su test de Gröbner complejo
  (Prop 12); nuestro análogo exacto es la certificación E4 del paso 3.
- **El enunciado original de V3** (`nivel 7 = {R₇, R₆⁺}` exacto y
  `nivel 8 = ∅`) queda como **criterio de cierre del paso 3**: E4 sobre
  los 479 del nivel 7 debe dar exactamente {R₇, R₆⁺}, y sobre los 1145
  del nivel 8, ∅. La parte alcanzable con condiciones cerradas quedó
  como regresión de baseline (los conteos de arriba).
- El filtro anti-mellizos es la parte de la distinción que SÍ es
  combinatoria y cerrada (mellizos ⇒ colinealidad ⇒ demasiadas
  distancias): mata las sombras de coincidencia "puras" desde n ≥ s+4.

## Soundness de los filtros (V2, parte combinatoria + E3)

`tests/filter_soundness_tests.rs`: filtros §1.1 sobre las 16 entradas de
E₈(4) y las 4 de E₉(4) y todos los prefijos de sus formas canónicas (igual
que en el paso 1). `tests/bnb_tests.rs` agrega la parte E3: **ninguna
config conocida (E₇(3), E₈(4), E₉(4)) ni ningún prefijo suyo recibe
`Infeasible`**, y todo certificado emitido en lotes reales verifica con el
verificador BigInt independiente.

## Corridas persistentes (paso 2)

```bash
# corrida por niveles reanudable (ejemplo: cadena s=5 hasta nivel 7):
setsid nice -n 19 env RAYON_NUM_THREADS=12 \
  ./target/release/e11_run \
  --dir ~/erdos/132/fewdist-runs/s5 --s 5 --to 7 \
  --max-nodes 100000 --max-depth 24 --certs \
  >> ~/erdos/132/fewdist-runs/s5/logs/run.log 2>&1 &

# gate R1 (mide E3 sobre el nivel 6 filtrado completo):
setsid nice -n 19 env RAYON_NUM_THREADS=12 \
  ./target/release/gate_r1 --max-nodes 100000 --max-depth 24 \
  --summary ~/erdos/132/fewdist-runs/gate-r1/summary.json \
  > ~/erdos/132/fewdist-runs/gate-r1/gate_full.log 2>&1 &
```

Estado observable: `<dir>/STATE` + markers `levels/level_NN.done`;
re-lanzar el mismo comando reanuda desde el último nivel completo (la
config de `run.json` debe coincidir EXACTAMENTE). Formato de nivel:
`FEWDLV01 · s · n · count · payload · SHA-256(payload)`; el hash por
nivel es el de V9 (determinismo 1 thread ≡ N threads, testeado).
Certificados CM por nivel en `certs/level_NN.cmcert.bin`
(`FEWDCMC1 · count · [len·vec · len·cert]*`), re-chequeables con
`verify_certs`. OJO: en niveles grandes los árboles de refutación pesan
(~5 bytes/caja, ~10⁴ cajas/candidato ⇒ el archivo del nivel 6 s=5 puede
irse a varios GB; el disco y la RAM de esta máquina lo bancan).

Corridas de esta máquina: `~/erdos/132/fewdist-runs/gate-r1/`
(gate completo, log + summary.json) y `~/erdos/132/fewdist-runs/s5/`
(smoke run s=5 hasta nivel 7, encolada tras el gate).

## DECISIONES del paso 2 (además de las del paso 1, abajo)

1. **E3 = factibilidad real del sistema CERRADO.** CM₃ ≥ 0 ∧ CM₄ = 0
   (+CM₅/CM₆ opcionales) sobre el simplex; la distinción `y_j ≠ y_k` NO
   poda (§2.5). Consecuencia medida y demostrada: las sombras
   (degeneraciones en caras/diagonales) sobreviven E3 por necesidad
   matemática — son configs planas degeneradas que satisfacen toda
   condición cerrada. El colapso S–Ö-completo exige el álgebra exacta
   del paso 3 (o la escalada Buchberger de §2.5-(ii)). El costo quedó
   igual DENTRO del presupuesto del gate R1.
2. **Forma de valor medio** en el B&B (no estaba en el diseño): sin
   ella la extensión natural de intervalos tiene error O(w) y el gate
   no convergía en presupuesto (~30 h proyectadas); con ella (error
   O(w²)) converge (~98% decidido con 100k nodos). Exacta en enteros
   escalados; el verificador acepta refutación por extensión natural O
   por valor medio (ambas sound).
3. **Búsqueda no confiada / verificación confiada:** la búsqueda corre
   en `i128` escalado (con guarda anti-overflow calculada por sistema:
   `deg·(d+1) + bits(Σ|coef|) + 4 ≤ 126`); los certificados se
   verifican con la aritmética diádica BigInt independiente (`dyadic`),
   que es la implementación de referencia. Tests: certificados de lotes
   reales verifican; certificados adulterados no.
4. **Filtro anti-mellizos** (no estaba en el diseño): sound por el
   argumento de colinealidad (bisectriz), activo desde n ≥ s+4; es la
   única parte de la "distinción" expresable combinatoriamente. No
   altera la cadena de regresión A.2 (inactivo en n ≤ 6 con s=5).
5. **mini-nauty sin invariantes de vértice:** la poda por invariantes
   NO es correcta para lex-min (la permutación minimizante puede
   arrancar en cualquier vértice); lo que hace tratable n=10–11 es la
   poda lex por prefijos (árbol de empates ≪ n!) + forma canónica por
   mejora iterada con cota greedy. Si n=11 la necesitara, la
   alternativa correcta es cambiar la DEFINICIÓN de forma canónica a
   una refinement-based — se evaluará en el paso 3 solo si R3 dispara.
6. **E2 chequea las n borraduras** (incluido el prefijo, que está por
   construcción): paranoia barata que protege las corridas reanudadas.
7. **Config de corrida inmutable:** `run.json` se compara textualmente
   al reanudar; cambiar parámetros = corrida nueva en otro directorio.

## DECISIONES del paso 1 (sin cambios)

1. **s de la regresión Table 3:** los conteos objetivo 3/24/956/370438
   son la fila **s=5** (el encargo decía s=6; la cadena s=6 análoga es
   Table 9: 25/1193/537230). Enumerador genérico en `s`.
2. **Canonicidad:** fuerza bruta como referencia (§2.3); el mini-nauty
   del paso 2 se testea exhaustivamente contra ella (V1).
3. **R₇⁺, R₉, R₉−1 (`known`):** colorings derivados de la estructura de
   órbitas del polígono regular (coordenadas en cuerpos cúbicos, fuera
   de `Q(√d)`); R8 por coordenadas exactas en `Q(√2)`.
4. **Filtros sobre el hijo completo:** la evaluación incremental por
   prefijo de la augmentación (§2.3) sigue pendiente (optimización,
   importa recién para n ≥ 8 con s=5 donde el árbol de hijos es 5^{n−1}).
5. **Determinismo:** recolectar + ordenar cada nivel (lex); los hashes
   SHA-256 por nivel de V9 existen desde el paso 2 (persistidos en
   `.bin`/`.meta.json`).

## Qué falta (paso 3 — certificación de hojas + extend12)

- **`algnum.rs` / `elim.rs`** (§2.6): aritmética en `Q[t]/(p)`,
  resultantes iteradas/subresultantes, aislamiento real por Sturm.
- **`leafcert.rs`**: certificación EXACTA por hoja — resolver el sistema
  CM deshomogeneizado, filtrar soluciones con `y` distinto-positivo
  (acá mueren las sombras, con álgebra exacta), char-poly de la matriz C
  de S–Ö Thm 11 por Faddeev–LeVerrier = certificado PSD+rango.
  Primer cliente: los 479 del nivel 7 s=3 (V3 exacta: {R₇, R₆⁺}) y los
  1145 del nivel 8 (⇒ ∅, g(3)=7). Después V4 (E₈(4)=15, E₉(4)=4).
- **`extend12.rs`** (§2.7): descenso n=12∧k=6.
- **Escalada opcional de E3** si los niveles s=5 ≥ 7 se inflan de
  sombras (R1-(i)/(ii)): poda de sombras por unicidad local
  (Krawczyk/Newton por intervalos sobre un subsistema cuadrado +
  chequeo exacto del punto degenerado) o Buchberger chico. Medir
  primero: E2 ya transfiere la poda y los conteos esperados caen rápido
  (S–Ö: 1565 → 635 → 228 → 62 → 15 → 3 → 0 sin re-filtrar fuerte).
- Evaluación incremental de filtros por prefijo en la augmentación
  (optimización para n ≥ 8).
