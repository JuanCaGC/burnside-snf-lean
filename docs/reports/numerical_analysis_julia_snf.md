# numerical_analysis_julia_snf — análisis numérico del cálculo de `BC_n(G)` en Julia

Escrito por Claude (IA) el 16 nov 2026 a petición del estudiante. Código analizado: `bc/BurnsideC.jl` del repositorio
`combinatorial-burnside-groups` en la rama `claude/clean-main` (`b13a14c`, ya en `main`). Todo lo medido se corrió en el Mac del
estudiante con Julia 1.12.4 y OSCAR/Nemo de su `Manifest.toml`; scripts y datos en
[`numerical_analysis_data/`](numerical_analysis_data/). Lo que no se midió se dice.

## 1. Qué problema numérico es (y cuál no)

Se calcula `ℤᴺ / rowspan(A)` con `A` entera, rala y rectangular (generadores = columnas, relaciones = filas). **No hay punto flotante en
ninguna parte del cálculo del grupo**, así que no hay errores de redondeo ni número de condición en el sentido usual. Lo que sí
importa, y es lo que se analiza:

| riesgo | dónde | estado |
|---|---|---|
| crecimiento de coeficientes («hinchazón intermedia») | eliminación y SNF | **medido, acotado en la práctica** (§3) |
| relleno de la matriz rala | eliminación de pivotes unitarios | **medido, ≈ nulo** (§3) |
| desbordamiento de enteros de 64 bits | `cokernel_group` | **tratado en el código** y 0 omisiones medidas |
| coste del SNF denso final | FLINT | trivial tras eliminar; **no** trivial sin eliminar (§4) |
| confianza en la librería (FLINT/Nemo) | SNF | sin certificado en la ruta rápida; con certificado en las 8 matrices (§5) |
| coste combinatorio (nº de generadores) | construcción de filas | **es el cuello de botella real** (§6) |

## 2. El algoritmo, tal como está en el código

1. GAP (`BCStructure`/`BCDirectData`): clases `[H,Y]` y matrices enteras de la acción de `Aut(H)`. Enteros exactos.
2. `CharCtx(d)`: caracteres de `H = ∏ ℤ/dᵢ` en base mixta, tablas `add` (`Int32`, `m×m` con `m = |H|`) y `neg`.
3. `bn_quotient` / `bc_direct`: generadores = multiconjuntos de tamaño `n` de caracteres que generan `Ĥ`; filas (V), (B2) con `Θ₂`, (C). Cada fila tiene
   **1 a 4 términos** (1 en (V); 2–3 en (B2) y (C); 4 con `Θ₂`), con coeficientes `±1` (media ≈ 2 por fila).
4. `cokernel_group` (`bc/BurnsideC.jl`, función `cokernel_group`): (a) *eliminación de pivotes unitarios*: elige una fila con una entrada `±1`, usa esa
   relación para despejar el generador (no cambia el cociente) y resta la fila de las demás; filas en orden de longitud, columna con
   menos filas (una heurística tipo Markowitz); (b) lo que queda se pasa a `snf` denso sobre `ℤ` (FLINT, precisión arbitraria).
   Las restas usan `Base.Checked`: si una operación se desbordaría **no se hace** y se conserva la fila pivote (el cociente es el mismo);
   un factor invariante que no cabe en `Int` da error explícito. Leído a mano: la lógica de omisión es correcta (las operaciones ya hechas
   son unimodulares, `ncols_left = ncols − neliminated` cuenta bien).
5. `certify_snf`: **sin** eliminación, `snf_with_transform` sobre la matriz original completa → `U,V,D`; es lo que se exporta a Lean.

## 3. Medidas: crecimiento y relleno (42 llamadas a `cokernel_group`, `numerical_analysis_data/numexp.tsv`)

Dos rutas (Teorema 5.2 por bloques, y definición directa) para S₃, S₄, D₅, D₇, A₅, C₂×S₃ y S₅ (n=2), más S₆ por el Teorema 5.2. Los resultados de
las dos rutas coinciden en los 6 casos donde se corrieron ambas.

| ruta | gens / filas (suma) | nnz por fila | fila más larga alcanzada | máx. \|entrada\| alcanzado | matriz densa restante | omisiones por desbordamiento |
|---|---|---|---|---|---|---|
| directa A₅ n=2 | 209 / 586 | 2.04 | 4 (inicial 4) | **2** | 22×3 | 0 |
| directa S₄ n=2 | 107 / 270 | 2.02 | 4 (inicial 4) | 2 | 13×3 | 0 |
| directa C₂×S₃ n=2 | 68 / 150 | 2.09 | 4 | 2 | 11×6 | 0 |
| Teo. 5.2 S₅ n=2 | 47 / 118 | 2.16 | 3 | 4 | 3×2 | 0 |
| Teo. 5.2 S₆ n=2 | 86 / 329 | 2.18 | 4 (inicial 3) | **8** | 6×3 | 0 |

* El relleno es **mínimo**: la fila más larga alcanzada es de 4 términos (en D₇ y S₆ sube de 3 a 4; en los demás no crece). Se elimina entre el 78 % y el 99 % de los generadores y el resto cabe en una matriz de a lo sumo 22×3.
* El mayor valor intermedio coincide con el mayor factor invariante (S₆: 8). No hay crecimiento exponencial de coeficientes en estos casos.
* Una cota de Hadamard para el producto de los factores invariantes sale como `≤ ∏‖fila‖ ≤ 2^{filas}` por bloque (filas con ≤ 4 entradas de módulo 1); sumando los bloques de S₆ eso es `2³²⁹`, mientras el producto real es `2⁴⁰`. La cota es válida pero muy floja.
* Los certificados guardados (`certs/*.txt`, A₅…S₆) tienen `U`, `V` y sus inversas con entradas de módulo **≤ 8** (densidad 0.8–15 %): el
  checker de Lean nunca maneja enteros grandes. En S₅ directo (2063×749) `snf_with_transform` dio `max|U| = 6`, `max|V| = 7`.

**Límite de lo anterior:** son 8 grupos con `n = 2`. No hay garantía teórica: la eliminación sin control de pivote puede, en general, tener crecimiento exponencial; aquí no lo tiene porque las filas son tan simples (2–4 términos `±1`) que se parece a reducir un complejo de cadenas. Para `n ≥ 3` y grupos mayores no se midió (S₇, S₈ corren en la validación «full» pero no se instrumentaron).

## 4. Hallazgo: elegir el algoritmo importa más que la precisión

En la matriz directa de S₅ (2063×749, 0.28 % no nulos):

| cálculo | tiempo | resultado |
|---|---|---|
| `snf(A)` (FLINT, sin eliminación previa) | **111.7 s** | `ℤ/2⁶ × ℤ/4`, rango 749 |
| `snf_with_transform(A)` (Nemo: HNF alternadas hasta diagonal, con `U`,`V`) | **0.53 s** | el mismo |
| `cokernel_group` (eliminación + `snf` de 22×3 como mucho) | < 0.01 s por grupo (la suma de `t_elim` y `t_snf` redondea a 0.00 en `numexp.tsv`) | el mismo |

Es decir: el `snf` plano es ~200 veces más lento **que el que además calcula transformaciones**, porque son algoritmos distintos (FLINT despacha
a Kannan–Bachem o Iliopoulos según tamaño y versión; la versión instalada de Nemo itera HNF; no comprobé qué rama toma exactamente la versión instalada, solo sus tiempos).
La eliminación de pivotes unitarios es la razón por la que la ruta rápida no sufre: deja un problema denso diminuto. Cualquier sustitución del `snf` por otro algoritmo
cambiaría el coste, no el resultado.

## 5. Confianza: qué hay y qué no

* **Hay** una verificación independiente de la ruta rápida: el rango módulo `p` de la matriz (aritmética en `𝔽ₚ`, no usa el SNF) cumple
  `ncols − rank_p(A) = (nº de factores invariantes divisibles por p) + rango libre`. Se comprobó para `p ∈ {2,3,5,7}` en S₄, A₅, C₂×S₃, S₅ y D₇ (n=2, matriz directa):
  **20 de 20 coinciden** (`numexp3.jl`). Es una comprobación barata y de otra naturaleza que la del certificado.
* **Hay** certificado exacto (comprobado por el kernel de Lean) para las 8 matrices del Teorema 5.2, y un tercer oráculo en Python con enteros de precisión arbitraria
  (23 de 23 valores, `STATUS.md` §5).
* **No hay** certificado de la ruta `cokernel_group` (los resultados de `validate.jl` se apoyan en FLINT y en el acuerdo entre implementaciones: 88 de 88).
  Los rangos módulo `p` dan cuántos factores son divisibles por `p`, no sus exponentes (no distinguen `ℤ/4 × ℤ/2` de `ℤ/2 × ℤ/2 × ℤ/2` salvo por el recuento total).

## 6. El cuello de botella es combinatorio, no numérico

Número de generadores de `B_n(H)`: multiconjuntos de tamaño `n` de `Ĥ` que generan `Ĥ`, `≈ |H|ⁿ/n!`. Del `scaling_log.txt` del repositorio de Julia (medido por la estudiante):
`He11 n=3` (|Ĥ|=121, ~3·10⁵ generadores) no terminó en ~8 min; la enumeración de clases de subgrupos de `S₁₀` no terminó en 10 min en GAP; `C₂⁵` tiene 5395 clases `[H,Y]`.
Memoria: `CharCtx.add` es `m×m` de `Int32` (`4m²` bytes) y `multisets(m,n)` se materializa entera antes de filtrar. `perm_closure` corta en 200 000 elementos y entonces usa solo los generadores
(bien: basta para las relaciones (C)). Ninguno de estos límites produce un resultado erróneo: o termina o no termina.

## 7. Recomendaciones (ninguna implementada)

1. Contar las omisiones por desbordamiento y avisar si hay alguna (hoy es silencioso). Coste: una variable.
2. Añadir `elementary_divisors` de FLINT o los rangos módulo `p` como comprobación opcional de `cokernel_group` (barato, de otra naturaleza).
3. Para certificar también la ruta rápida: registrar los pivotes de la eliminación (son operaciones unimodulares sencillas) y combinarlos con `U,V` del bloque denso.
4. Si algún día se necesita `n ≥ 3` con `|Ĥ|` grande: no el SNF sino la generación de las filas es lo que hay que reducir (agrupar por órbitas de `Aut(H)`, que el Teorema 5.2 ya hace en parte).
5. No comparar certificados byte a byte entre ejecuciones: el desempate de pivotes depende del orden de los diccionarios; el grupo es invariante, el certificado no.

## 8. Qué no se hizo

No se instrumentó `n ≥ 3`, S₇/S₈, ni los grupos de `scaling.jl`; no se probó una versión de FLINT distinta de la instalada; no se hizo un análisis de la complejidad de las partes de GAP; la cota de Hadamard se calculó a mano y no está comprobada con código.
