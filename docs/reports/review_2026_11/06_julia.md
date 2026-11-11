# 06 — Revisión del código Julia (`/Users/juancagc/Groups`, commit `055d1b5`)

Revisor C. Fecha: 2026-11-10/11. Solo lectura sobre `/Users/juancagc/Groups`; todo lo ejecutado salió de una
copia en `/private/tmp/claude-501/-Users-juancagc-Final-CAFM-Lean/9edd8f4d-542a-4d27-9a3e-f66929386649/scratchpad/C/`.

## 1. Resumen

* **No encontré ningún hallazgo crítico ni alto.** No encontré ningún valor que contradiga al artículo ni ningún
  error matemático en `bc/BurnsideC.jl`.
* Leí `BurnsideC.jl` completo (680 líneas) contra §4–§5 del artículo. La enumeración de `H`, `Y`, las clases
  `[H,Y]`, las relaciones (O), (V), (B) en sus dos casos, (C), el término `Θ₂` con `H̄ = ker(b₁−b₂)` y la lectura
  de la forma normal de Smith son correctas (confianza: leído).
* OSCAR 1.8.2 (Julia 1.12.4) carga sin instanciar nada. Reproduje: nivel `quick` **48/48**, `crosscheck`
  **36/36** (31 comparaciones definición directa vs. Teorema 5.2 + 5 de redundancia), `verify_certificates.jl`
  correcto, `demo`, y `gl_vanishing_check.jl` (salida idéntica a la guardada).
* Escribí un programa Python **independiente** (forma de Smith entera exacta propia) para `B_2(Z/N)` y
  `B_2(Z/N)/(−1)`: coincide con Julia y con la fórmula diédrica del artículo para `p = 5, 7, 11, 13, 17, 19, 23`.
  Además muestra que la lectura *literal* de (B) (sin separar el caso `b₁ = b₂`) da grupos distintos que
  **contradicen** al artículo (por ejemplo `Z/4` en lugar de `BC_2(S_3) = Z/2`). Esto confirma la convención
  elegida en el código, que era el punto de interpretación más delicado.
* El certificado guardado `snf_certificates.txt` se regenera **byte a byte idéntico** (estabilidad entre
  ejecuciones), y la copia en el repositorio Lean (`certs/snf_certificates.txt`) es idéntica.
* Los hallazgos son de nivel medio o bajo: aritmética `Int64` sin comprobar en la eliminación (ya señalado en
  R2, sigue sin corregir), el verificador de certificados no lee el archivo guardado, una ecuación mal
  etiquetada en `REPORT.md`, y los resultados nuevos (`S₉`, módulos `GL`) tienen un solo camino de cálculo.
* Ninguno de los parches 0001–0006 de la revisión anterior (R2) está aplicado: el repositorio sigue en `055d1b5`.
* No revisé a fondo la familia `gl_*` (solo dos archivos completos y varias salidas). Ver §7.

## 2. Qué revisé y cómo

| material | cómo |
|---|---|
| `bc/BurnsideC.jl` (680 líneas) | leído completo, función por función, contra el artículo pp. 5–13 |
| `bc/bc_structure.g`, `bc_structure_tom.g`, `tomlib.jl` | leídos completos |
| `bc/validate.jl`, `validation_output.txt` | leídos; `quick`, `crosscheck`, `demo` ejecutados |
| `bc/verify_certificates.jl`, `snf_certificates.txt` | leído; ejecutado; archivo regenerado comparado con `cmp` |
| `bc/scaling.jl`, `scaling_log.txt`, `scaling_run2.sh`, `validate_tomlib.jl` | leídos, no ejecutados |
| `README.md`, `bc/REPORT.md` (530 líneas) | leídos completos |
| `bc/paper.pdf` pp. 3–19 y `bc/paper.txt` (tabla de `S_n`, `He_p`, `D_4`) | leídos; valores comparados con `validate.jl` |
| `bc/gl_action.jl`, `gl_tracked_elimination.jl`, `gl_vanishing_check.jl` (+ salida) | leídos completos; el último ejecutado |
| `bc/gl_verify.jl` (primeras 70 líneas), salidas `gl_verify_p5`, `gl_steinberg_check`, `gl_classify_p5`, `gl_verify_p17_time` | leídos por encima |
| `bc/bc_note.tex` | solo las líneas 110–150, 404–412, 586–594 y una búsqueda de afirmaciones |
| `docs/reports/R2_julia_review.md` | leído completo; `L2L5_julia_oracle.md` solo los títulos |

Ejecuciones (todas desde la copia; envoltorio `runjl.py` con límite de tiempo y medida de memoria):

| ejecución | resultado | tiempo | RSS máx. |
|---|---|---|---|
| `validate.jl quick` | `passed: 48 failed: 0` | 22.2 s | 1991 MB |
| `validate.jl crosscheck` | `passed: 36 failed: 0` | 18.1 s | 2227 MB |
| `verify_certificates.jl` | todo `true`; 6 casos límite + 3 entradas inválidas | 14.7 s | 2095 MB |
| `validate.jl demo` | `C₂×S₃`: factores invariantes `[2,2,2,2,2,4]` | 14.7 s | 2037 MB |
| `gl_vanishing_check.jl` | 17 líneas idénticas a `gl_vanishing_check_output.txt` | 13.6 s | 2051 MB |
| `hand.jl` (mío) | ver §4 y hallazgos | 19.3 s | 2071 MB |
| `b2_independent.py` (mío, Python puro) | ver §4 | < 5 s | despreciable |

Nota honesta: cargar OSCAR ya ocupa unos 2.0 GB de RSS máximo, así que varias ejecuciones superaron
ligeramente el límite de 2 GB (hasta 2.23 GB). No hay forma de evitarlo con OSCAR.

Al terminar, `git status --short` en `/Users/juancagc/Groups` muestra solo los dos archivos sin seguimiento
que ya estaban (`bc/gl_vanishing_check.jl` y su salida). No escribí nada allí.

Archivos de salida: `out_validate_quick.txt`, `out_cross.txt`, `out_verify.txt`, `out_demo.txt`,
`out_vanish.txt`, `out_hand.txt`, `out_b2_python.txt`, todos en
`/private/tmp/claude-501/-Users-juancagc-Final-CAFM-Lean/9edd8f4d-542a-4d27-9a3e-f66929386649/scratchpad/C/`.

## 3. Hallazgos

| ID | severidad | dónde | qué | confianza |
|---|---|---|---|---|
| C1 | media | `bc/BurnsideC.jl:228–230`; copia en `bc/gl_tracked_elimination.jl` | eliminación con `Int64` sin comprobar desbordamiento | leído |
| C2 | media | `bc/verify_certificates.jl:71`; `bc/snf_certificates.txt` | el verificador regenera el archivo y nunca lo lee | reproducido |
| C3 | media | `bc/REPORT.md` (sección «Results beyond the paper»), `bc_note.tex:328–330` | `BC_2(S₉)` y los resultados `GL` tienen un solo camino de cálculo, sin certificado | leído |
| C4 | media | `bc/REPORT.md:305` frente a `:217` | `BC_2(F_5²)` aparece con dos valores distintos (uno es `B_2`, la pieza superior) | reproducido |
| C5 | baja | `bc/BurnsideC.jl` (todo) | parches 0001–0006 de R2 sin aplicar | leído |
| C6 | baja | `bc/validate.jl:142–145`, `bc/REPORT.md:84` | el desglose en 3 clases de `PSL(2,7)` se afirma pero no se comprueba automáticamente | reproducido |
| C7 | baja | `bc/BurnsideC.jl:496` (`npairs`), `:409` (`bn_quotient`) | entradas no validadas: grupo trivial lanza `ArgumentError`; permutación de tamaño incorrecto lanza `BoundsError` | reproducido |
| C8 | baja | `bc/BurnsideC.jl:634`, `:215` | orden de filas / elección de pivote dependen del orden de iteración de `Dict` | leído |
| C9 | baja | `bc/bc_note.tex:127–136` | la «comprobación independiente» comparte la convención de (B) y el álgebra lineal con el camino principal | leído |
| C10 | baja | `bc/Project.toml`, raíz del repositorio | sin `[compat]`, sin CI, sin pruebas con `Test`; dos archivos sin seguimiento; `bc_note.tex` ignorado por git | leído |

### C1 (media) — Aritmética `Int64` sin comprobar en la eliminación

* **Dónde:** `bc/BurnsideC.jl:228–230`:
  ```julia
  f = row2[c] * ε
  for (k, v) in row
      nv = get(row2, k, 0) - f * v
  ```
  El mismo bucle está copiado a mano en `bc/gl_tracked_elimination.jl`.
* **Qué y por qué importa:** `Row = Dict{Int,Int}`. Si un coeficiente intermedio supera `2^63`, Julia no avisa:
  el valor da la vuelta y el grupo calculado sería incorrecto sin ningún error. Para los valores del artículo
  esto no importa (coinciden todos). Importa para los valores **nuevos** (`S₉`, `He₇`, piezas superiores con
  `p ≤ 23`), que no tienen otra comprobación (C3). La parte posterior sí es segura: `snf` de Nemo usa enteros
  exactos y `Int(d)` (línea 263) lanza excepción si no cabe.
* **Intento de refutación:** R2 midió el coeficiente máximo en `He₇, n=3`: 11 886, muy lejos de `2^63`. Los
  pivotes son siempre `±1` y las filas iniciales tienen entradas de valor absoluto ≤ 2, así que el riesgo real
  es pequeño. Por eso es media y no alta. No lo medí para `S₉`.
* **Cómo comprobar / corregir:** aplicar el parche `docs/patches/julia/0005-checked-arithmetic.diff`
  (`Base.Checked.checked_mul` / `checked_sub`) y repetir `S₉` y las piezas superiores: debe dar los mismos
  valores sin `OverflowError`. Coste esperado: pocos puntos porcentuales de tiempo.

### C2 (media) — `verify_certificates.jl` no verifica el archivo guardado

* **Dónde:** `bc/verify_certificates.jl:71`: `open(joinpath(@__DIR__, "snf_certificates.txt"), "w") do io`.
* **Qué y por qué importa:** el programa construye `A`, llama a `certify_snf`, comprueba **en memoria**
  `U*A*V == D` (producto exacto con `BigInt`) y `det U, det V = ±1` (Bareiss exacto, sin llamar a Nemo), y
  después **sobrescribe** `snf_certificates.txt`. No existe en el repositorio Julia ningún programa que lea ese
  archivo y lo compruebe. Si alguien edita el archivo, nada lo detecta. `bc_note.tex:112–122` habla de un
  certificado «independently-checkable»: es cierto en principio, pero el repositorio no trae el comprobador del
  archivo. Además el archivo solo cubre `S₃` y `S₄` con `n = 2`, y solo tiene los bloques `A, U, V, D` (sin
  `Uinv`, `Vinv`, que el formato de Lean sí exige).
* **Atenuantes (comprobados):** el archivo regenerado es idéntico byte a byte al guardado el 23 de septiembre
  (`cmp` → idéntico), y es idéntico a `certs/snf_certificates.txt` del repositorio Lean. El repositorio Lean
  tiene su propio generador (`scripts/gen_cert.jl`, que incluye `BurnsideC.jl` y añade `inv(U)`, `inv(V)`) y el
  núcleo de Lean es quien de verdad comprueba esos certificados. Así que la cadena Julia → Lean no depende de
  este punto.
* **Cómo corregir:** separar en dos programas: uno que escribe y otro que **lee** el archivo y comprueba
  (unas 30 líneas de Python sin dependencias bastan). Opcional: escribir también `Uinv`, `Vinv` para que el
  archivo del repositorio Julia tenga el mismo formato que `certs/*.txt`.

### C3 (media) — Resultados más allá del artículo con un solo camino de cálculo

* **Dónde:** `bc/REPORT.md`, sección de resultados nuevos (`BC_2(S₉) = (Z/2)^529 × (Z/4)^80 × (Z/8)^17 ×
  (Z/16)^2 × (Z/3)^11 × Z^11`; rangos de `BC_1(AGL(1,p))`; estructura de `GL_r(F_p)`-módulo);
  `bc_note.tex:328–330`.
* **Qué y por qué importa:** para `S₉` el único apoyo es una ejecución del camino del Teorema 5.2. La
  definición directa (`bc_direct`) es inviable para ese tamaño, no hay certificado y no hay segunda
  implementación. `bc_note.tex:328` lo etiqueta correctamente como «new/unverified», así que la afirmación es
  honesta; el hallazgo es que el apoyo es débil, no que el texto engañe. El riesgo específico para `S₉` no es
  el álgebra lineal (los bloques por clase son pequeños y se repiten) sino la parte de GAP: la enumeración de
  `Y` con `IntermediateSubgroups` y las órbitas, que para `S₉` nunca se cruzó con otra fuente.
* **Qué sí tiene apoyo doble:** las piezas superiores `B_2(F_p²)` tienen `gl_verify.jl` como segunda ruta para
  el carácter, y `gl_action.jl` comprueba con `@assert` que la acción preserva el retículo de relaciones
  (leído; no ejecutado). Para `p = 5` reproduje `B_2(F_5²) = (Z/5)² × Z^46`.
* **Cómo comprobar:** (a) ejecutar `validate_tomlib.jl` con `S₉` si TomLib lo trae (no lo comprobé) y comparar
  el número de clases `[H,Y]`; (b) contar las clases `[H,Y]` de `S₉` por una fórmula independiente (tabla de
  marcas); (c) generar un certificado por bloques (§5, opción P4) y pasarlo por Lean.

### C4 (media) — `REPORT.md` da dos valores distintos para `BC_2(F_5²)`

* **Dónde:** `bc/REPORT.md:217`: `$\mathcal{BC}_2(\mathbb F_5^2)=(\mathbb Z/5)^2\times\mathbb Z^{70}$`;
  `bc/REPORT.md:305`: `torsion: $\mathcal{BC}_2(\mathbb F_5^2)=(\mathbb Z/5)^2\times\mathbb Z^{46}$`.
* **Qué:** la línea 305 debería decir `B_2(F_5²)` (la pieza superior, `H = Y = F_5²`), no `BC_2`. Tal como está
  escrita, la ecuación es falsa y contradice la línea 217. Es un error de notación en un informe publicado, no
  un error de cálculo; `bc_note.tex:429` lo escribe bien (`\B_2(C_5^2)`).
* **Evidencia (reproducido, `out_hand.txt`):**
  ```
  BC_2(C5xC5) = (Z/5)^2 × Z^70          (12 clases con H = C5, cada una Z^2, más la pieza superior)
  top piece B_2(F_5^2) = (Z/5)^2 × Z^46
  ```
* **Cómo corregir:** cambiar `\mathcal{BC}_2` por `\mathcal B_2` en la línea 305.

### Hallazgos bajos (una línea cada uno)

* **C5.** El repositorio sigue en `055d1b5`; los seis parches de R2 solo existen como `.diff` en
  `docs/patches/julia/`. En particular siguen: filas (C) para toda la clausura del grupo de permutaciones
  (`BurnsideC.jl:453–456`), la prueba `min_generators(h.d) > n` *después* de calcular `char_perm` y
  `perm_closure` (`:538–542`), y `IntermediateSubgroups` como punto caliente en `bc_structure.g`.
* **C6.** `REPORT.md:84` dice que el desglose de `PSL(2,7)` coincide con el del artículo; `validate.jl` no tiene
  `check_summands` para ese grupo. Lo comprobé a mano y **coincide**: `C3 → Z/2`, `C4 → Z/2`, `C7 → Z/2 × Z`
  (`n = 2`) y `C7 → Z/2` (`n = 3`). Basta añadir una llamada a `check_summands`.
* **C7.** `bc(symmetric_group(1), 2)` lanza `ArgumentError: reducing over an empty collection` (la suma de
  `npairs` sobre una lista vacía). `B.bn_quotient([6], 2, [[1,2,3]])` lanza `BoundsError` (no se valida la
  longitud de la permutación). `bc(G, 0)` devuelve `0` en silencio (fuera de alcance, documentado). En
  cambio `char_perm` sí valida (`action matrix is not an automorphism`) y `ab("Z/0")` devuelve `0`.
* **C8.** `bc_direct` recorre `for ((i, y, β), _) in col` (`:634`) con `col` un `Dict`: el orden de las filas no
  es canónico. `cokernel_group` elige el pivote recorriendo un `Dict` (`:215`). Ninguno cambia el grupo. Solo
  afectaría a la estabilidad de una matriz exportada desde `bc_direct` entre versiones de Julia; el
  exportador del repositorio Lean (`scripts/export_direct_symbols.jl:74`) ordena sus líneas, lo que lo atenúa.
  El camino del Teorema 5.2 (el que produce los certificados) no usa `Dict` para el orden.
* **C9.** `bc` y `bc_direct` comparten `CharCtx`, `generates_all`, `cokernel_group`, los datos de GAP **y la
  convención de (B) para entradas iguales**. `bc_note.tex:133–136` reconoce lo del álgebra lineal, pero no lo de
  la convención. Por tanto las 31 comparaciones no pueden detectar un error de convención. El experimento
  Python de §4 cierra este hueco para `H` cíclico y `n = 2`. Conviene decirlo en la nota.
* **C10.** `Manifest.toml` está fijado y con seguimiento (bien). Faltan: sección `[compat]` en `Project.toml`,
  CI, y un conjunto de pruebas con `Test` (hoy la prueba es `validate.jl`). `bc/gl_vanishing_check.jl` y su
  salida no tienen seguimiento y no se citan en `README.md`, `REPORT.md` ni `bc_note.tex` (la salida es correcta
  y reproducible). `bc_note.tex`, `bc_note.pdf`, `CODEX_LOG.md` y `guia/` están en `.gitignore`: el repositorio
  público no contiene la nota que describe el método.

## 4. Lo que está bien

### 4.1 Corrección matemática de `BurnsideC.jl` (leído contra el artículo)

| pieza | veredicto | por qué |
|---|---|---|
| Enumeración de `H` (`bc_structure.g`) | correcto | clases de conjugación de subgrupos abelianos no triviales con `ConjugacyClassesSubgroups` |
| Enumeración de `Y` | correcto | `H ≤ Y ≤ Z_G(H)`: `[H] ++ IntermediateSubgroups(C,H) ++ [C]` (esa función excluye los extremos; el caso `C = H` se trata aparte) |
| Clases `[H,Y]` | correcto | órbitas de `N_G(H)` sobre los `Y`; estabilizador `Normalizer(N, Y) = N_G(H) ∩ N_G(Y)` |
| Caracteres (`CharCtx`) | correcto | base mixta respecto de `IndependentGeneratorsOfAbelianGroup`; índice 1 = carácter cero; tabla de suma `m × m` |
| Condición de generación (`generates_all`) | correcto | cierre por sumas (BFS) igual a todo `H^∨`; el atajo `min_generators(d) > n ⇒ 0` es correcto (no hay símbolos) |
| Dirección de la acción (`char_perm`) | correcto, y no importa | usa `b ↦ b∘(x ↦ x^g)`. En el camino del Teorema 5.2 solo importa el **grupo** de permutaciones inducido, y `g ↦ g⁻¹` es una biyección del estabilizador. En `bc_direct` sí importa y se usa la dirección correcta (`β^a(x) = β(a⁻¹xa)`, mapa `cinv[a]`) |
| (O) | correcto | los símbolos son multiconjuntos ordenados (`sort`) |
| (B), entradas distintas no nulas | correcto | `β = β₁ + β₂` con `β₁ = (b_i − b_j, b_j)`, `β₂ = (b_i, b_j − b_i)`, para **todos** los pares `i < j` (`:425–437`) |
| (B), entradas iguales no nulas | correcto según p. 10 | `(b,b,…) = (0,b,…)` con coeficiente 1; es la convención que el artículo enumera en la p. 10 |
| (V) | correcto | `b_i + b_j = 0` con ambos no nulos, incluido `b_i = b_j` con `2b = 0` |
| Pares con una entrada cero | correcto | (B) sobre `(b, 0, …)` da exactamente `(b, −b, …) = 0`, que el código ya impone como (V) |
| (C) en el camino 5.2 | correcto | una fila por cada permutación del grupo inducido que mueve `β` |
| `bc_direct`: símbolos | correcto | `β` de longitud `r ≤ n`, caracteres no nulos que generan; todos los `H` abelianos y todos los `Y` |
| `bc_direct`: `Θ₂` | correcto | presente si y solo si ningún `b_t` está en `⟨b₁−b₂⟩`; `H̄ = ker(b₁−b₂)`; `β̄ = β|_{H̄}` (queda una entrada repetida, equivalente por (4.1)) |
| `bc_direct`: (C) solo para generadores de `G` | correcto | `G` actúa de verdad sobre los símbolos y (V), (B2) se imponen sobre todos: `s − (ab)s = (s − bs) + (bs − a(bs))` |
| `cokernel_group` | correcto | eliminar un pivote `±1` no cambia el conúcleo; rango libre = columnas restantes − rango; unidades descartadas; columnas nulas cuentan como libres |
| `certify_snf` | correcto | `snf_with_transform` de Nemo sobre la matriz densa; la comprobación posterior es exacta |

### 4.2 Valores frente al artículo (§6)

Comparé los valores de `validate.jl` con `paper.txt` cifra por cifra (tabla de `S_n`, `He₃`, `He₅`, `D₄`) y con
el PDF (el resto). **No hay ninguna discrepancia.**

| valor | fuente en el artículo | cómo se comprueba | lo ejecuté |
|---|---|---|---|
| `BC_2, BC_3` de `S₃…S₆` | tabla §6.3 | automático (`quick`) | sí |
| `BC_2, BC_3` de `S₇, S₈` | tabla §6.3 | automático (`full`) | **no** (solo la transcripción guardada) |
| `S₄`, `A₅`, `C₂×S₃`: desglose por clase | §6.3–6.5 | automático (`check_summands`) | sí |
| `PSL(2,7)`: desglose por clase | §6.4 | **a mano** (C6) | sí, coincide |
| `ASL(2,3)`, `PSL(2,7)`, `A₆`, `n = 2, 3, 4` | §6.4 | automático | sí |
| `D₄`, `He₃`, `He₅`, conteos `3p+5`, `p+1` | §6.2 | automático | sí |
| `BC_2(D_p)`, `p ∈ {5,…,31,101}` | fórmula p. 15 («computer experiments suggest») | automático contra la fórmula | sí |
| `BC_2(C₃) = Z`, `BC_2(S₃) = Z/2` | p. 8 | automático + Python | sí |
| `BC_2(S₉)`, `AGL(1,p)`, módulos `GL`, `B_m(F_2^m)` | **no están en el artículo** | una sola ruta (C3) | solo `B_m(F_2^m)` y `F_5²` |

La cuenta «88 comprobaciones» del `README.md` cuadra: 48 (`quick`) + 4 (`S₇`, `S₈`) = 52 comparaciones con el
artículo, más 31 + 5 = 36 de `crosscheck`.

### 4.3 Comprobación independiente en Python

`b2_independent.py` (Python puro, forma de Smith entera propia, escrito a partir de las relaciones; no leí
ningún programa Python del repositorio Lean). Dos convenciones: `p10` (la del código) y `literal`
(`(a₁,a₂) = (a₁−a₂,a₂) + (a₁,a₂−a₁)` para **todos** los pares, que da `(b,b) = 2(0,b)`).

| `N` | Python `p10`: `B_2(Z/N)/(−1)` | Julia `BC_2(D_N)` | fórmula del artículo | Python `literal` |
|---|---|---|---|---|
| 3 | `Z/2` | `Z/2` (= `BC_2(S₃)`) | — (p. 8: `Z/2`) | `Z/4` |
| 5 | `(Z/2)^2` | `(Z/2)^2` | `(Z/2)^2` | `(Z/2)^2 × Z/4` |
| 7 | `(Z/2)^2 × Z/4` | igual | igual | `(Z/2)^4 × Z/8` |
| 11 | `(Z/2)^5 × Z/5 × Z` | igual | igual | `(Z/2)^8 × Z/4 × Z/5 × Z` |
| 13 | `(Z/2)^6 × Z/7 × Z^2` | igual | igual | `(Z/2)^10 × Z/4 × Z/7 × Z^2` |
| 17 | `(Z/2)^7 × Z/3 × Z/8 × Z^5` | igual | igual | `(Z/2)^14 × Z/3 × Z/16 × Z^5` |
| 19 | `(Z/2)^9 × Z/3 × Z/5 × Z^7` | igual | igual | `(Z/2)^16 × Z/3 × Z/4 × Z/5 × Z^7` |
| 23 | `(Z/2)^10 × Z/4 × Z/11 × Z^12` | igual | igual | no calculado |

Sin el cociente por `−1`, también coinciden Python `p10` y Julia: `B_2(Z/N) = Z^2`, `Z/2 × Z^3`,
`Z/5 × Z^6`, `Z/7 × Z^8` para `N = 5, 7, 11, 13`, y además `N = 2, 3, 4, 6, 8, 9`.

Conclusiones: (1) el código Julia y un programa independiente dan el mismo grupo; (2) la convención `p10` es
la que reproduce el artículo; la lectura literal no. Las dimensiones también cuadran con el certificado de
Lean `certs/d5_n2.txt`: `A` es `26 × 16` = (24 filas no nulas + 2) × (14 + 2 columnas), bloque `C₅` más bloque
`C₂`.

Nota honesta: mi primera versión del programa omitía la relación `(0,a) ~ (0,−a)`. El resultado era el mismo
(se deduce de `(0,a) = (a,a)` y `(a,a) ~ (−a,−a)`), pero corregí el programa y lo volví a ejecutar; la tabla es
de la versión corregida.

### 4.4 Determinismo y certificados

* `snf_certificates.txt` regenerado hoy = archivo del 23 de septiembre, byte a byte (misma versión de Julia y
  OSCAR). Copia en el repositorio Lean: idéntica.
* `bc_structure(S₄)` y `bc_structure(C₂×S₃)` dan los mismos generadores y matrices en una segunda llamada dentro
  de la misma sesión, incluso después de consumir 1000 números aleatorios de GAP.
* No probé estabilidad entre versiones distintas de GAP/OSCAR; ahí el orden de
  `IndependentGeneratorsOfAbelianGroup`, `SmallGeneratingSet` y `ConjugacyClassesSubgroups` puede cambiar, y con
  él la matriz `A` (no el grupo). `Manifest.toml` fijado protege de esto.
* No hay punto flotante en ningún cálculo matemático (solo en tiempos). Los índices empiezan en 1 con el
  carácter cero en el índice 1; no encontré errores de desplazamiento.
* `verify_certificates.jl`: producto exacto con `BigInt`, determinante exacto por Bareiss (no usa la inversa ni
  Nemo), comprueba diagonal, no nulos primero y cadena de divisibilidad. Correcto.
* `gl_tracked_elimination.jl`: la sustitución hacia atrás para `E` es correcta, y `gl_action.jl` no depende de
  esa derivación: comprueba con `@assert` `J*E = 1`, `A*E*V` dentro del retículo diagonal, y que cada
  generador de `GL₂` preserva el retículo de relaciones (leído, no ejecutado).

## 5. Opciones de mejora / optimización

Los tiempos de `S₇`–`S₁₀` vienen de `scaling_log.txt`, `validation_output.txt` y de R2; **no los medí yo**.
Datos: GAP `S₇` 0.57 s, `S₈` 4.9 s, `S₉` 51 s (171 s según R2, de los cuales 108 s en `IntermediateSubgroups`
para `H = ⟨(12)⟩`), `S₁₀` no termina en 10 min. El álgebra lineal es despreciable para `S_n` (los bloques se
guardan en caché por `(d, n, grupo de permutaciones)`).

| opción | ganancia esperada | coste | ¿cambia el formato del certificado? |
|---|---|---|---|
| P1. Sustituir `IntermediateSubgroups(C, H)` por los subgrupos de `C/H` (H es central en `C = Z_G(H)`) y órbitas de `N/H` | elimina el punto caliente de `S₉` (≈ 60 % del tiempo según R2); probablemente acerca `S₁₀` | medio (GAP, ≈ 30 líneas) | no |
| P2. Parche 0001: filas (C) solo para generadores, no para toda la clausura | menos filas por un factor ≈ \|Aut\|/nº de generadores | bajo (ya escrito) | no el formato; sí cambia la matriz `A` |
| P3. Parche 0002: reducir por órbitas antes de construir la matriz | menos columnas | medio | no el formato; sí cambia `A` (y su tamaño) |
| P4. Certificado **por bloques**: un certificado por cada tipo distinto `(d, n, grupo)` más su multiplicidad | `U`, `V` pasan de tamaño (suma)² a suma de cuadrados; para `S₆` (70 clases) y `S₈` (587 clases) hay pocos tipos distintos; el tiempo en Lean baja en la misma proporción | medio en Julia; en Lean hace falta el lema «conúcleo de una suma directa por bloques» | **sí** (lista de bloques con multiplicidad) |
| P5. Certificado con traza de eliminación (`E`, `J`, `M` como en `gl_tracked_elimination.jl`) y Smith solo del residuo | el residuo denso es diminuto (`S₄` directo: 13 × 3; `A₅`: 22 × 3) | alto en Lean (nuevo comprobador) | **sí** (bloques nuevos) |
| P6. Parche 0005: aritmética comprobada | ninguna en tiempo; cierra C1 | bajo | no |
| P7. Mover `min_generators(h.d) > n` antes de `char_perm` / `perm_closure` | pequeña, salvo en grupos con muchos `H` de rango alto | trivial | no |
| P8. Para piezas superiores grandes (`p = 17`: 11.6 GB, 8 min según `gl_verify_p17_time.txt`) usar `cokernel_group` sin matrices `E` densas cuando solo se quiere el grupo | memoria de GB a MB | bajo | no aplica |
| P9. Lector de certificados independiente + `Uinv`, `Vinv` en `snf_certificates.txt` | cierra C2 | bajo | unifica con el formato de `certs/*.txt` |

Recomendación de orden: P6 y P9 (baratos, cierran hallazgos), después P1 (rendimiento de `S₉`/`S₁₀`), después
P4 (es la que más ayuda a Lean para `S₇`, `S₈`).

## 6. Experimentos para el revisor principal

Ningún experimento de Lean resolvería una duda de mi dimensión. Propongo estos, de Julia y Python:

1. **Nivel `full` (no lo ejecuté: `S₇`, `S₈`).** Desde una copia de `bc/`:
   `julia --project=/Users/juancagc/Groups/bc validate.jl full`. Resultado esperado: `passed: 52 failed: 0`,
   con `BC_2(S_7) = (Z/2)^57 × (Z/4)^12 × (Z/8)^2 × Z/3` y `BC_2(S_8) = (Z/2)^290 × (Z/4)^30 × (Z/8)^6 × Z/16 ×
   (Z/3)^2 × Z`. Memoria: más de 2 GB.
2. **Desbordamiento (C1).** En una copia, aplicar `docs/patches/julia/0005-checked-arithmetic.diff` y ejecutar
   `bc(symmetric_group(9), 2)` y `B.bn_quotient([13,13], 2, Vector{Int}[])`. Esperado: ningún `OverflowError` y
   los mismos valores que `REPORT.md`. Si salta `OverflowError`, C1 pasa a crítico para ese valor.
3. **Programa Python independiente.**
   `python3 /private/tmp/claude-501/-Users-juancagc-Final-CAFM-Lean/9edd8f4d-542a-4d27-9a3e-f66929386649/scratchpad/C/b2_independent.py 5 7 11 13`.
   Esperado: las filas `p10` de la tabla de §4.3, iguales a la línea «dihedral formula».
4. **Cruce Julia ↔ Lean de una matriz.** Comparar el bloque `A` de `certs/d5_n2.txt` (26 × 16) con la
   presentación que imprime `b2_independent.py` para `N = 5` (14 generadores) más el bloque de `C₂`
   (2 generadores, 2 filas). Esperado: mismo conúcleo `(Z/2)^2`; las matrices no tienen por qué ser iguales
   fila a fila.
5. **Lector del certificado guardado (C2).** Escribir un lector de `snf_certificates.txt` y comprobar
   `U*A*V = D` y `det = ±1` para los dos bloques. Esperado: correcto (el archivo es idéntico al regenerado).

## 7. Lo que no revisé

* **Familia `gl_*`:** no leí `gl_classify_p3.jl`, `gl_classify_p5.jl`, `gl_classify_p7.jl`, `gl_action_p5.jl`,
  `gl_action_p7.jl`, `gl_action_r3.jl`, `gl_mtx_r3.g`, `gl_steinberg_check.jl`, `gl_make_report.py`,
  `gl_verify_action.py`, ni el resto de `gl_verify.jl` (solo las primeras 70 líneas). No ejecuté ninguno salvo
  `gl_vanishing_check.jl`. No puedo respaldar ni refutar: la descomposición del carácter de `Z^46`, la no
  escisión para `p = 5, 7`, la identificación con el módulo de Steinberg para `p = 2`, ni la tabla `p = 3…17`.
* **Informes:** `gl_module_notes.md`, `gl_module_codex_report.md`, `gl_r3_codex_report.md`,
  `gl_p7_codex_report.md`, `CODEX_LOG.md` no leídos. `bc_note.tex` solo parcialmente (ver §2).
* **`L2L5_julia_oracle.md`** solo los títulos; los `.diff` de `docs/patches/julia/` solo a través de R2.
* **Ejecuciones no hechas:** `validate.jl full` (`S₇`, `S₈`), `S₉`, `scaling.jl`, `validate_tomlib.jl`, cualquier
  cosa de más de 2 GB. Los tiempos de §5 no son míos.
* **Rango de `BC_1(AGL(1,p))`:** no recalculado.
* **`paper_yang_site.pdf`** (versión posterior): no comparada con `paper.pdf`.
* **Estabilidad del certificado entre versiones** de Julia/OSCAR/GAP: no probada (solo entre ejecuciones con
  las mismas versiones).
* **Desbordamiento:** no instrumenté el coeficiente máximo; me apoyo en la medida de R2 para `He₇`.
* La afirmación sobre TomLib y `S₉` en C3(a) es una sugerencia; no comprobé que TomLib traiga `S₉`.
