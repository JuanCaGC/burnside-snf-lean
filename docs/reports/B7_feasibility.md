# B7 — estudio de viabilidad: matrices de Julia (Teorema 5.2) ⇒ teoremas sobre `BC_n(G)` para grupos grandes

Estudio **de solo lectura** (6 nov 2026, sobre `master` 9d21239). No se modificó ningún archivo salvo este; no se corrió `lake build` ni `lake env lean`.
Etiquetas: **LEÍDO** (de un archivo/informe del repo, con ruta), **MEDIDO** (un comando que corrí hoy), **ESTIMADO** (mi cálculo, no medido), **NO HECHO**.
**Nada de lo que sigue está demostrado**: son propuestas de enunciado y de plan. Las cifras de líneas y de tiempo son estimaciones.

## 0. Resumen (3 hechos y recomendación)
1. **LEÍDO.** Hoy el eslabón que falta es *un solo lema* (L11 «Lema 5.1», más L12 = datos): `theorem52` (R7) da `BC ≃ BC′` y `BCprime_decomp` (R7, L10) ya descompone `BC′` por clases `[H,Y]`, pero nadie ha identificado cada bloque con el `B_n(Ĥ)/(C)` operacional de Julia. Sin L11 no hay camino de la matriz de Julia a la definición salvo pasar por el modelo completo, que para S₅ no cabe.
2. **MEDIDO.** S₅ es mucho más grande que A₅ para la ruta directa (156 subgrupos, 749 símbolos, ≤ 15 040 filas, 13 948 llamadas a `closure`: 2.6×, 3.6×, 5.1×, 5.3× lo de A₅), y A₅ ya necesitó 9–10 GB por módulo (R9). En cambio, el *bloque* de S₅ de Julia es diminuto: **16 clases `[H,Y]`, 206 pares `(H,Y)`, matriz 142×68**.
3. **LEÍDO + MEDIDO.** Para S₃, S₄, C₂×S₃ el enlace «matriz de Julia ↔ definición» ya existe (`Thm52Cross.lean`, `PsiS3.lean`); para **A₅** faltan solo ≈ 25 líneas de pegamento (existen `BC2_A5` y `A5_sparse_group`, y `Thm52Cross` no las une); **D₅, D₇** son pequeños (24/74 y 41/146 símbolos/filas, menos que C₂×S₃: 68/163). Los únicos grupos con matriz de Julia certificada y *sin* enlace posible por el modelo son **S₅ y S₆**.

**Recomendación (detalle en §5):** (a) esta semana, barato: los corolarios cruzados de A₅ (y, si se quiere, D₅/D₇ por la ruta del modelo); (b) intentar **B7-lite = L11 general («Teorema 5.2 completo», sin datos) + instancia D₅**, con una *puerta de decisión el 17 nov*; (c) S₅ solo si la puerta se pasa con ≥ 6 días de margen; (d) **no** intentar S₅ por la ruta directa. Si solo se logra la mitad, el hito valioso es (b) sin S₅.

---

## 1. Qué enunciaría un «teorema B7» y de qué piezas se arma

**Enunciado (boceto, para `G = Equiv.Perm (Fin 5)`, `n = 2`; nombres existentes verificados con `grep`, el resto es propuesta):**
```lean
-- FreeSym, relBC: SNFCert/Roadmap/Thm52Sym.lean, Thm52Conj.lean (R7)
theorem BC2_S5_abstract :
  Nonempty ((FreeSym (Equiv.Perm (Fin 5)) 2 ⧸ (relBC true : Submodule ℤ _)) ≃+
    Π i : Fin (List.replicate 6 2 ++ [4]).length, ZMod ((List.replicate 6 2 ++ [4]).get i))
```
(el lado derecho es literalmente el de `S5_sparse_group`, `SNFCert/SparseInstances.lean:154`). Variante más fuerte y más informativa: `... ≃+ Coker (SparseMat.toMat 142 68 Data.Sparse.S5.A)`, o con una `blockMat` definida en Lean (ver §2.3).

**Cadena de armado (todo salvo L11/L12 ya existe):**
```
BC_n(G) = FreeSym ⧸ relBC true
  │ theorem52 (Thm52Conj)                              LEÍDO, R7
BC′_n(G) = FreeSym ⧸ relBC false
  │ BCprime_decomp (Thm52Decomp, L10)                  LEÍDO: ≃ ∏_{c ∈ clases de pares (H,Y)} (símbolos de c)/(relaciones en c)
∏_c Q_c
  │ L11a  Q_c ≃ Q(H₀,Y₀): conjugar al representante    NO HECHO
  │ L11b  (C) solo para N_G(H₀)∩N_G(Y₀)               NO HECHO
  │ L11c  rellenar con ceros: multiconjuntos de ≤ n caracteres no nulos ↔ n-multiconjuntos de Ĥ₀   NO HECHO
∏_c B_n(Ĥ_c)/(C_c)                 ← el «Teorema 5.2» del artículo, completo
  │ L12   coordenadas de Ĥ_c ≅ ∏ ℤ/dᵢ, clases completas y distintas, matriz por bloques   NO HECHO
Coker(blockMat)  ≃  Coker(A_Julia)  ≃  Π ZMod dᵢ         (S5_sparse_group, ya certificado)
```
Alternativa a «≃ Coker(A_Julia)»: patrón `PsiS3`/`PresentedIso.lean` (`cokerEquivOfCert`: seis matrices `Q,R,P₁,P₂,M,N` y cuatro ecuaciones por `decide +kernel`). **MEDIDO/LEÍDO:** ese patrón requiere la matriz del *modelo* (26×11 en S₃); para S₅ sería 15 040×749, así que *no* sirve para S₅ y solo sirve para relacionar `blockMat` (generada en Lean) con la `A` de Julia (142×68), que es pequeña.

**Qué se confía.** Base de confianza del teorema para S₅ = kernel de Lean + Mathlib + las definiciones `Sym/Rel/theta/relBC` de R7 (las que la estudiante lee en D1) + la definición nueva de `B_n` operacional + el enunciado. **Julia queda fuera de la base** si Lean recalcula clases y `blockMat` él mismo (§2.3): Julia solo entrega (i) un certificado SNF (no confiable, el kernel lo comprueba) y (ii) pistas que el kernel verifica. Sigue **sin** cubierto: que `Equiv.Perm (Fin 5)` sea el grupo previsto (trivial), que R7 sea la definición del artículo (revisión D1), `n ≠ 2`, y todo grupo sin enumeración (`GroupEnum`) o sin estructura de subgrupos calculada.

## 2. La brecha matemática

### 2.1 Qué es exactamente la matriz de Julia (LEÍDO: `~/Groups/bc/BurnsideC.jl` l. 382–553, `bc_structure.g`, `R2_julia_review.md` §6)
`A_Julia` = **suma directa de las presentaciones `bn_quotient`**, una por clase `[H,Y]` (S₅: 16 bloques, 68 columnas totales; A₅: 5 bloques, 26 columnas):
* clases de pares: `ConjugacyClassesSubgroups` → H abeliano ≠ 1 hasta conjugación; para cada H, las órbitas de `Y` (H ≤ Y ≤ C_G(H)) bajo `N_G(H)`; estabilizador `S = N_G(H)∩N_G(Y)` (`bc_structure.g`);
* columnas del bloque: **n-multiconjuntos de Ĥ con ceros permitidos que generan Ĥ** (Ĥ en coordenadas de `IndependentGeneratorsOfAbelianGroup`, d = órdenes);
* filas: por cada par de posiciones `i<j`: (B) `b_i≠b_j` ambos ≠0: `β = β₁+β₂` con `(b_i−b_j,…)`, `(…,b_j−b_i)`; (B=) `b_i=b_j≠0`: `(b,b,…) = (0,b,…)`; (V) `b_i+b_j=0` ⇒ `β=0` (y si `2b=0`, `(b,b,…)=0`); y (C) `β − p(β)` para cada `p` en la clausura de las permutaciones de Ĥ inducidas por `S`.
  **Sin término Θ₂** (por eso es el lado `BC′`).

### 2.2 Qué hay en R7 que le corresponde (LEÍDO: `R7_thm52_lean.md` §1–§2, `Thm52*.lean`)
| Julia | R7 / repo | estado |
|---|---|---|
| (V), (B=), (B) sin Θ₂ | `Rel false`: `Rel.V`, `Rel.eq` (4.1), `Rel.b2` con `theta false = 0` (`Thm52Rel.lean`) | definido, `relCore false` |
| (C) con todo `g∈G` | `relC` (`Thm52Conj.lean`) | definido |
| clases `[H,Y]` | `ClsRel`, `symClass`, `BCprime_decomp` (`Thm52Decomp.lean`, 209 líneas) | **demostrado** (L10) |
| `B_n(Ĥ)` con ceros | — | **no existe** |
| Lema 5.1 (clase ≃ `B_n(H)/(C_{(H,Y)})`) | — | **= L11, NO HECHO** (`R7` §3, `R4` §7.1) |
| matriz por bloques | `Data.Sparse.S5.A` (certificado SNF), sin lazo con R7 | L12, NO HECHO |

Diferencias de convención que el lema debe absorber (LEÍDO en `R2` §6): (i) relleno con ceros (`n` = longitud del vector relleno) frente a `1 ≤ card β ≤ n` no nulos; (ii) caracteres en coordenadas de GAP frente a funciones `G → Circle` con `mulIndicator`; (iii) acción `b^g(h)=b(h^g)` (Julia) frente a `b(g⁻¹hg)` (spec); (iv) (C) por el *subgrupo de Aut(H)* generado (Julia) frente a todo `g ∈ G` sobre símbolos (Lean).

### 2.3 Lemas a formalizar, en orden (ESTIMADO; el patrón de tamaño: la pista B6 entera fueron ≈ 5 500 líneas, LEÍDO con `wc -l SNFCert/Roadmap`)
| # | lema | contenido | líneas | riesgo principal |
|---|---|---|---|---|
| L11-0 | def. `Bn H n S` (REVIEW) | grupo abeliano finito `H`, `Ĥ`, relaciones (V),(B=),(B) con ceros, cociente por la acción de un subgrupo `S ≤ Aut H` | 120 | el estudiante debe leerla; coherencia con E1/E2 de R4 |
| L11a | normalizar a representante | para cada clase elegir `g_s` con `(s.conj g_s).H = H₀, .Y = Y₀`; el mapa es independiente módulo `(C_S)`; las relaciones (V),(4.1),(B2′) son `conj`-equivariantes | 400–500 | `Sym` guarda funciones `G → Circle`; la independencia de la elección de `g_s` y la equivariancia de `Rel false` (hoy solo hay `Psi_conj`, `rF_conj`) |
| L11b | (C) basta con `N_G(H₀)∩N_G(Y₀)` y se puede pasar a generadores | los `g` que no estabilizan cambian de clase de pares | 100 | menor |
| L11c | relleno con ceros | biyección `{β : card 1..n, no nulos, generan}` ↔ `{n-multiconjuntos con ceros, generan}`; correspondencia de las tres familias de relaciones (análogo, en spirit, a `RelBridge*` de B6b: ≈ 2 300 líneas allí) | 350–600 | `Sym.gen` (núcleo común trivial) vs «generan Ĥ» (B1 `gen_iff_closure_eq_top`, ya probado, ayuda) |
| L12a | coordenadas | `H₀ = ∏⟨gᵢ⟩`, `Ĥ₀ ≃ ∏ ℤ/dᵢ`; la acción de `S` como permutación de índices | 250 | reutilizar `CharBridge` (1 079 líneas) |
| L12b | `blockMat` computable (port de `bn_quotient`) y `Coker blockMat ≃ Bn …` | **conviene que Lean la defina y recertifique su SNF** en vez de comparar con `A_Julia` literalmente (el orden de columnas/filas de Julia depende de `multisets`, `CharCtx`, `perm_closure`); si se quiere ligar a `A_Julia`: `cokerEquivOfCert` con matrices pequeñas (142×68) | 250 | fidelidad del port; opcional |
| L12c | clases completas e irredundantes | desde `subgroups_complete` (B4) y `ClsRel`: la lista de 16 representantes cubre todo par y no repite | 300 | **requiere la lista de subgrupos de S₅ en el kernel** (§3) |
| L12d | instancia S₅ | `GroupEnum` de `Perm (Fin 5)` (script tipo `gen_a5_enum.py`, 120 elementos), etapas de subgrupos, 16 representantes, ensamblaje | 200 a mano + generadas | tiempo/memoria de las etapas de subgrupos |
| | **total** | | **≈ 1 800–2 600** | |

Observación (ESTIMADO, no probada): una vez que Lean calcula `blockMat` por su cuenta, el certificado SNF de Julia para S₅ (`S5.lean`) ni siquiera hace falta; Julia solo sirve de comprobación cruzada del resultado `(ℤ/2)⁶×ℤ/4`.

## 3. La alternativa barata: extender la ruta directa del modelo a S₅

**Cifras (MEDIDO hoy con `scripts/count_symbols.py` y un script mío en el scratchpad; coinciden con `R1_data/symbol_counts.txt`):**

| | A₅ | S₅ | S₅/A₅ |
|---|---|---|---|
| \|G\| | 60 | 120 | 2.0× |
| subgrupos / abelianos ≠1 | 59 / 36 | 156 / 86 | 2.6× / 2.4× |
| símbolos (n=2) | 209 | 749 | 3.6× |
| filas tras `dropTrivialRows` (cota sup.) | 2 939 | 15 040 | 5.1× |
| llamadas a `closure` (joinStep) | 2 633 | 13 948 | 5.3× |
| pares `(H,Y)` / clases `[H,Y]` | 51 / 5 | 206 / 16 | 4× / 3.2× |
| matriz del modelo | 2 939×209 | ≤ 15 040×749 | |
| matriz de Julia | 45×26 | 142×68 | |

(Mi cálculo de pares y clases, MEDIDO, reproduce los bloques que anotan `certs/*.txt` y `gen_more.log`: 16 en S₅, 5 en A₅, 2 en S₃, D₅ y D₇; en S₅ **los 156 subgrupos son 2-generados** — unirlos con un elemento más no produce subgrupos nuevos —; para S₄ obtuve 38 pares y 11 clases, número de bloques que no verifiqué contra el certificado de S₄.)

**Qué limita (LEÍDO `R9_a5_fast.md` §0, §2.5, §3.3):** A₅ costó 583 CPU-s sobre el piso en 26 módulos, con **9.3 GB** privados en `Base` (`tab_eq` de una pieza, tabla de 3 600 entradas) y **≈ 7.7 GB** en `SubStep` (ordenación de ≈ 1 800 candidatos); las dos correcciones (tabla por filas, ordenación por piezas) fueron *resultados negativos* para A₅ (>10 CPU-min de elaborador; 325 CPU-s de literales).
**ESTIMADO para S₅:** la tabla tiene 14 400 entradas (4×) ⇒ `Base` de una pieza ≈ 20–37 GB, **más que los 24 GB del Mac**; la ordenación tiene ≈ 9 500 candidatos (5.8×, cuadrática ⇒ ≈ 30× el tiempo y memoria mayor); chunks ≈ 1 600 CPU-s, cobertura ≈ 600 CPU-s, rondas de subgrupos ≈ 1 500 CPU-s ⇒ total del orden de **6 000–15 000 CPU-s (2–4 h)**, además de un generador en Python que ya tardó ≈ 15 min para A₅. **Veredicto (ESTIMADO): no realista en 26 días con ≤ 2 sesiones pesadas y 24 GB**; probabilidad de éxito ≲ 15–20 %; y daría *un* grupo (S₅), sin generalidad ni S₆. Su único valor sería ser un tercer cheque independiente de la matriz de S₅.

**Lo que sí es realista por la ruta del modelo (ESTIMADO + MEDIDO):** D₅ (24 símbolos, ≤ 74 filas) y D₇ (41, ≤ 146) son *menores* que C₂×S₃ (68, 163); F4 midió D₅ = 3 s en el verificador genérico (`F4_bc_cert_auto.md`); D₇ (|G|=14) no medido. A₅: `BC2_A5` y `A5_sparse_group` ya existen y `Thm52Cross.lean` no los une (**NO HECHO**; no compilé el corolario).

**Ojo:** la enumeración de subgrupos de S₅ en el kernel (156 subgrupos) es *también* necesaria para L12c (ver §2.3), aunque no hagan falta símbolos ni filas. Costo de esa etapa por analogía con A₅ (≈ 54 % de los 583 CPU-s) × 5.3 llamadas × recargo por |G| ⇒ ESTIMADO ≈ 1 500–2 500 CPU-s y el mismo riesgo de memoria en la ordenación. Mitigación posible (NO probada, no demostrada): partir de los 14 400 pares de generadores de Python y comprobar `closure{a,b}` + completitud con el argumento «unir con un elemento más no da nada nuevo»; eso exige un lema nuevo de completitud (≈ +150 líneas).

## 4. Tercera opción: no escalar, reforzar la historia
Piezas baratas, todas por rutas ya probadas (ESTIMADO 0.5–2 días en total):
1. `thm52_A5_iso_BCModel` (≈ 25 líneas en `Thm52Cross.lean`) y, con `#bc_cert`/F4, el mismo corolario para D₅ (y D₇ si el verificador genérico lo aguanta). Con eso quedan «Julia ↔ definición» por el modelo en **S₃, S₄, C₂×S₃, A₅, D₅, D₇**.
2. Un certificado `Ψ` explícito para S₄ al estilo `PsiS3` (542×107 contra 54×32): hoy `Thm52Cross` solo dice «dos computaciones dan el mismo grupo»; el certificado diría «la matriz de Julia se relaciona con el modelo por el mapa de Ψ», lo que es evidencia *estructural* del Teorema 5.2 y no una coincidencia numérica. Costo: ≈ 1 sesión + productos de matrices dispersas (patrón de C1; `decide` con matrices densas de Mathlib sería lento: S₄ 54×32 ≈ 34 s).
3. Independencia del orden de enumeración y segundo exportador SNF (ya hay Python vs OSCAR; R6/R8 dan la ruta modular).
**Qué no aportan:** nada de esto toca S₅/S₆ ni cierra el hueco «matriz de Julia ≡ definición para G general». Es historia más sólida para la defensa, no un resultado nuevo.

## 5. Recomendación, presupuesto y qué revisa la estudiante
**Calendario (hoy 6 nov; congelación 2 dic ≈ 26 días; ≤ 2 sesiones pesadas a la vez; 1–2 días por sesión; el progress check del 25 nov no necesita nada de esto, `next_steps.md` §6):**

| fechas | trabajo | sesiones |
|---|---|---|
| 6–9 nov | §4.1: corolarios cruzados A₅ (y D₅/D₇ si caben) — barato, se entrega aunque todo lo demás falle | 1 ligera |
| 8–15 nov | **L11 general**: (A) L11-0 + L11a + L11b; (B) L11c + L12a, en paralelo ((B) trabaja con `(H,Y)` fijo, no depende de (A)); luego pegamento | 2 pesadas en paralelo + 1 de pegamento |
| **17 nov** | **PUERTA**: ¿L11 general compila y está pegado? Si no, parar y quedarse con §4 | – |
| 17–24 nov | L12b + instancia **D₅** (8 subgrupos, 2 clases): primer teorema B7 real; consistencia con la ruta del modelo | 1 pesada |
| 24 nov–1 dic | solo si se pasó la puerta con margen: S₅ (GroupEnum, etapas de subgrupos, 16 representantes) | 1–2 pesadas |
| 2 dic | congelar; lo que no esté compilando no entra | – |

**Probabilidades (ESTIMADO, intuición, no medida):** L11 general a tiempo ≈ 50–60 %; D₅ dado L11 ≈ 85 %; S₅ dado lo anterior ≈ 35–40 % (⇒ S₅ total ≈ 20 %).
**Hito que sigue siendo valioso si solo se logra la mitad:** *L11 general + instancia D₅ (o D₇)*. Equivale a formalizar el **Teorema 5.2 completo del artículo** (R7 solo tiene la primera mitad `BC ≃ BC′`) y a validar el código de bloques de Julia por una ruta independiente del modelo, aunque S₅ quede como «paper + Julia». Si ni L11 se logra, queda §4 (ya muy defendible).
**Riesgos transversales:** carga de revisión (D1 es el riesgo principal de `next_steps.md` §6; B7 añade definiciones nuevas); memoria si se solapan sesiones de Lean; el elaborador con `Sym` basado en funciones `G → Circle`; no vender B7 como «Julia verificado» si solo hay D₅.

**Qué debe revisar la estudiante (enunciados suyos):**
1. La definición `Bn` operacional (REVIEW): relaciones (V),(B=),(B) con ceros y acción de `S` — contra el Lema 5.1 y las convenciones E1/E2 de R4.
2. El enunciado de L11: qué es `S = N_G(H)∩N_G(Y)`, la convención de acción (iii) y que (C) se impone por el subgrupo de Aut(H) generado.
3. Los datos de clase: que el enunciado final no dependa de Julia (si Lean recalcula) o, si se liga a `A_Julia`, que `blockMat` coincida con `bn_quotient`.
4. El teorema final (grupo, `n`, el grupo explícito del lado derecho) y la frase honesta del write-up: «S₅: `BC_2(S₅)` formalizado desde la definición de R7 a través de L11 + datos verificados», o «S₅: paper + Julia» si no se llega.

## 6. NO HECHO / no verificado
* No se leyó el artículo (solo `docs/spec`, R4, R7); no se compiló ni se comprobó nada en Lean. Los nombres Lean citados se verificaron con `grep`, no con el compilador.
* Los conteos de §3 son MEDIDOS con scripts de Python no confiables (copias en el scratchpad de la sesión, **fuera del repo**: `…/scratchpad/count_symbols_x.py`, `…/scratchpad/pairs.py`; reproducen valores publicados en `R1_data/symbol_counts.txt`); los tiempos y memorias para S₅ son extrapolaciones (R9 mismo marca su extrapolación a S₅ como CONJETURA).
* No se abrió `docs/guide/` ni `TRUST.md` más allá de los pasajes citados; no se miró si `d3-demo` o `d1-packet` dicen algo contradictorio sobre B7.
