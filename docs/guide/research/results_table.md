# Tabla de resultados del proyecto

> **Estado (2 dic 2026): documento histórico.** La hoja canónica es [`docs/STATUS.md`](../../STATUS.md). Este archivo se escribió el 5–6 nov y se tocó por última vez el 12 nov: **no recoge el Lema 5.1 y la forma fuerte de (5.2) (22 nov) ni las decisiones del 22–28 nov** (`B_n(H)` operativo, `n = 0`, `strict`) y conserva filas históricas; si dice otra cosa, vale STATUS.

Una sola tabla con todos los resultados de cabecera de `docs/reports/` (C1–C9, R1–R6), `NOTES.md` y el paper.
Fecha de la revisión: 2026-11-05, rama `claude/gifted-turing-qe1yy7` sobre `master` (`8321a1f`).
**Actualización D2 (misma fecha, `master` `9d5124f`):** se añadieron las filas RT-A10 a RT-A12, RT-C16, RT-C17, RT-H7 y la sección I (RT-I1 a RT-I6) para L6, A2, R9/A5, F4, R7, B1, B2, B3 y la auditoría GPT. Para esas filas "PROVED-Lean" significa: el informe de la tarea dice que el archivo compila con axiomas estándar **y** yo comprobé con `grep` (script `fq.py` del informe D2, ver V16) que el nombre existe en `master`. No corrí Lean (la tarea D2 lo prohíbe).

## Cómo leer las etiquetas de estado

| estado | significa | qué hay que creer |
|---|---|---|
| **PROVED-Lean** | existe un teorema en `SNFCert/` y el informe dice que `lake build` es verde con axiomas estándar | el kernel de Lean + el *enunciado* (que hay que leer) |
| **PROVED-papel** | prueba escrita a mano en un informe; **no** está en Lean | que la prueba sea correcta (léela) |
| **COMPUTED** | un programa del repo lo dice (se da el comando); no es demostración | el programa; se dice si hay validación cruzada |
| **CONJECTURE** | patrón numérico, sin prueba | nada: es un dato |
| **READ** | tomado de una fuente nombrada ([PDF] = paper, leído por mí; o un informe/notas) | la fuente |

**Importante sobre "PROVED-Lean".** En este contenedor **no hay Lean/lake instalado** (`which lake` vacío) y la tarea no pedía build. Por eso:
no re-ejecuté `lake build` ni `#print axioms`. Lo que sí hice para estas filas es (a) comprobar con `grep` que la declaración existe con ese nombre
y ese fichero, y (b) comprobar que no hay `sorry`, `native_decide` ni `axiom` en los módulos alcanzables desde `SNFCert.lean` (V14). El hecho de que
"compila y solo usa `propext, Classical.choice, Quot.sound`" lo toman los informes (C1, C7, C9, R1, R4, R6) y `NOTES.md`; para mí es **NO VERIFICADO** (de segunda mano).
Antes del progress check corre `lake build` y `lake env lean SNFCert/Axioms.lean` tú mismo.

**Actualización Docs-B6 (5–6 nov 2026, `master` `103a96d`):** se añadieron RT-A13, RT-H8 y RT-I7 a RT-I11 (A6, segunda auditoría Codex, B4, B6a, B6b, B6c) y se corrigieron RT-C9, RT-I3, RT-I4 y RT-I5, que decían que B4/B6 no estaban en `master`. Mismo criterio que D2: «PROVED-Lean» = el informe de la tarea dice que compila con axiomas estándar **y** el nombre existe en `master` (V17); no corrí Lean ni LaTeX. Lo único medido en conjunto es el gate de CI de una sesión (`docs/design/project_map.md` §6: 9 gates pasan en `46d5d37`), que yo no repetí.

Los ids de fila llevan prefijo `RT-` (p. ej. `RT-C2`) para no confundirlos con las tareas C1–C9/R1–R6 ni con los ids de `open_questions.md` (`OQ-…`).
La columna **mi comprobación** remite a las verificaciones V1–V17 de la sección final.
"—" = no la comprobé yo (solo informes).

---

## A. Núcleo en Lean: del cokernel al certificado

| id | enunciado | estado | dónde | cómo se comprobó | mi comprobación |
|---|---|---|---|---|---|
| RT-A1 | Teorema 1: `U A V = D`, `U,V` unimodulares ⇒ `Coker A ≃+ Π j, ZMod \|dⱼ\|` | PROVED-Lean | `SNFCert/Core.lean:157` `coker_equiv_pi_zmod` | `lake build` (NOTES "Status"); C5 §1 auditó que el enunciado dice lo que dice | V14 (existe, sin sorry) |
| RT-A2 | Teorema 2: `Coker A ≃+ ℤ^{freeRank} × Π ZMod (torsionInvariants)` | PROVED-Lean | `SNFCert/Torsion.lean:154` `coker_equiv_free_prod_torsion` | ídem; C5 §1: `torsionInvariants` son invariantes solo si hay cadena de divisibilidad | V14 |
| RT-A3 | `Certificate.check = true ⇒ Nonempty (Coker A ≃+ …)` (inversas por un lado ⇒ unimodular) | PROVED-Lean | `SNFCert/Checker.lean:57,91` | C5: `check_eq_true_iff` en `NegativeTests.lean:58`; casos sintéticos con `m≠n`, matriz cero, etc. | V14 |
| RT-A4 | Checker disperso `SparseCertificate.sound` (misma conclusión; `T=U·A`) | PROVED-Lean | `SNFCert/Sparse/Soundness.lean`; informe C1 §3 | C1: 6 tests negativos (`*_corrupt_check = false`) | V14 |
| RT-A5 | El checker rechaza certificados corruptos y cubre casos `m≠n`, matriz cero, orientación `[[2,3]]` vs `[[2],[3]]` | PROVED-Lean (decide) | `SNFCert/NegativeTests.lean`; C5 §2 | `decide +kernel` | — |
| RT-A6 | Los teoremas anteriores solo dependen de `propext, Classical.choice, Quot.sound` | PROVED-Lean (según informes) | `SNFCert/Axioms.lean` | C1, C7, C9, R1 (§0.9) | **NO VERIFICADO** (no hay `lake`) |
| RT-A7 | Tiempos: S₄ 54×32: denso ≈34 s (Mac) → disperso 0.4 s; C₂×S₃ ≈57 s → 0.8 s; S₆ 591×259 11.6 s | MEASURED (cloud 4 cores) | C1 §2 | `scripts/bench_sparse.py` | — |
| RT-A8 | R1: `S3/S4/C2S3_check` ahora se prueban desde los certificados dispersos (115/177 s → ~20 s); `lake build` completo 235 s dentro de un cgroup de 8 GB | MEASURED + PROVED-Lean (enunciados sin cambios) | `SNFCert/Sparse/Bridge.lean`, `SparseSmall.lean`; R1 §0 | R1 midió | — |
| RT-A9 | `Matrix.det` es inviable (Leibniz) incluso a 7×7 ⇒ se usa `U*Uinv=1` | MEASURED | `NOTES.md` "Design findings" | `decide +kernel` falló 39 s | — |
| RT-A10 | L6: `#snf_cert "f" … target t as T` — el teorema habla de **tu** matriz `t` (`Matrix` o `List (List ℤ)`); el kernel prueba `toMat A = t` entrada por entrada y la forma exacta; un certificado válido de otra matriz se rechaza | PROVED-Lean (según L6) + tests `#guard_msgs` | `SNFCert/Cert/Target.lean` `sparse_group_target`, `dense_group_target`; `SNFCert/Cert/TestTarget.lean`; L6 §1–2 | S₄ con `target`: ≈1.5 s de kernel + ≈3 s de elaborador (MEASURED, máquina cargada, una corrida; el tiempo de punta a punta no se separó) | V16 (existe) |
| RT-A11 | L6 `strict`: añade `SmithDiag d` (cadena `d₀∣d₁∣…`, `dᵢ≥0`) y concluye `List.IsChain (· ∣ ·)` de la lista de torsión; sin `strict` la lista es *una* lista de factores cíclicos | PROVED-Lean (según L6) | `SNFCert/Cert/Target.lean` `SmithDiag`, `torsionInvariants_isChain` | tests `diag(2,3)` rechazado por `strict`. **No** se formaliza la unicidad de los factores invariantes | V16 |
| RT-A12 | A2: `#bc_auto` publica en la caché solo tras validar (archivo temporal → chequeo → `rename`); límite de tiempo `snfCert.oracleTimeoutSec` (600 s por defecto) con limpieza del grupo de procesos | tests (no hay teorema nuevo) | `SNFCert/Lib/BCAuto.lean`; `SNFCert/Lib/TestBCAutoCache.lean`; A2 | MEASURED: 8 tests, 8.2 s; Julia real C₃ 21.7 s, y con límite de 3 s se mata y la caché queda vacía. No probado: Windows, dos ejecuciones simultáneas. Es robustez, **no** un sandbox | V16 |
| RT-A13 | A6 (correcciones a la 2.ª auditoría Codex): el límite de tiempo de `#bc_auto` cubre también los *pipes* de stdout/stderr (un descendiente que sigue en el grupo de procesos muere; uno que sale del grupo no); `#snf_cert … target` rechaza términos que dependan de axiomas distintos de `propext`/`Classical.choice`/`Quot.sound` (guarda del elaborador, **no** del kernel); se publica el texto validado, no el archivo del productor (los dos `rename` siguen sin ser una transacción); el gate downstream ya no oculta un `lake build` fallido | tests (no hay teorema nuevo) | `SNFCert/Lib/BCAuto.lean`, `SNFCert/Cert/Cmd.lean` (`checkTargetAxioms`), `experiments/downstream/{run,test_gate}.sh`; `docs/reports/A6_audit2_fixes.md` | cada hallazgo se **reprodujo** antes de arreglarlo (p. ej. 6083 ms con límite de 1 s; `#print axioms` con `injected`); tras el arreglo, 1086 ms. No probado: dos escritores concurrentes, descendientes que salen del grupo. Es robustez, **no** un sandbox | V17 (existencia del informe) |

## B. Certificados reales de la ruta Teorema 5.2 (Julia → Lean)

Todos son PROVED-Lean **de un enunciado sobre la matriz**: `Coker (toMat m n Data.X.A) ≃+ …`. **No** prueban que esa `A` sea la matriz de relaciones de `BC_n(G)`
(`CLAUDE.md`, "The gap that Lean does NOT close"; ese hueco lo cierran C2/C7/R9 solo para S₃, S₄, C₂×S₃ y A₅, ver sección C). Mi comprobación (V9): los cuatro conjuntos
`U·A·V=D`, `U·Uinv=I`, `V·Vinv=I`, `D` diagonal, recalculados en Python con enteros, **y** un SNF propio de `A` que no mira `D`, coinciden en todos los archivos probados.

| id | grupo, n=2 | matriz A | valor | teorema Lean | valor en el paper [PDF] | mi comprobación |
|---|---|---|---|---|---|---|
| RT-B1 | S₃ | 10×7 | ℤ/2 | `S3_group` (`Instances.lean:183`) | ℤ/2 (§6.3) | V3 |
| RT-B2 | S₄ | 54×32 | (ℤ/2)³ | `S4_group` (`Instances.lean:197`) | (ℤ/2)³ (§6.3) | V3 |
| RT-B3 | C₂×S₃ | 59×42 | (ℤ/2)⁵×ℤ/4 | `C2S3_group` (`InstancesC2S3.lean:108`) | (ℤ/2)⁵×ℤ/4 (§6.5) | V3, V9 |
| RT-B4 | A₅ | 45×26 | (ℤ/2)³ | `A5_sparse_group` (`SparseInstances.lean:58`) | (ℤ/2)³ (§6.4) | V3, V9 |
| RT-B5 | D₅ | 26×16 | (ℤ/2)² | `D5_sparse_group` (`:90`) | — (fórmula §6.2: p=5) | V6, V9 |
| RT-B6 | D₇ | 50×29 | (ℤ/2)²×ℤ/4 | `D7_sparse_group` (`:122`) | — (fórmula §6.2: p=7) | V6, V9 |
| RT-B7 | S₅ | 142×68 | (ℤ/2)⁶×ℤ/4 | `S5_sparse_group` (`:154`) | (ℤ/2)⁶×ℤ/4 (§6.3) | V4, V9 |
| RT-B8 | S₆ | 591×259 | (ℤ/2)³¹×(ℤ/4)³×ℤ/8 | `S6_sparse_group` (`:186`) | (ℤ/2)³¹×(ℤ/4)³×ℤ/8 (§6.3) | V4, V9 |

Nota (incidente documentado en `NOTES.md`): una primera corrida de "C₂×S₃" calculó `BC₂(S₆)`; el valor de S₆ de arriba es exactamente el que da el paper para S₆, lo que explica la aserción de Julia que lo detectó.

## C. `BC_n(G)` definido dentro de Lean y comparado con otras rutas

| id | enunciado | estado | dónde | cómo se comprobó | mi comprobación |
|---|---|---|---|---|---|
| RT-C1 | `BC₂(S₃) ≃+ ℤ/2` **desde la definición**: `Nonempty (BCModel 2 s3E ≃+ ZMod 2)` | PROVED-Lean | `SNFCert/BC/BC2S3.lean:52` `BC2_S3`; C2 | kernel; matriz de relaciones 26×11 | V14 |
| RT-C2 | `BC₂(C₂×S₃) ≃+ (ℤ/2)⁵×ℤ/4` desde la definición | PROVED-Lean | `SNFCert/BC/BC2C2S3.lean:93` `BC2_C2S3`; C7 | cómputo por etapas (literales generados, teoremas `cómputo = literal`) + certificado disperso | V14 |
| RT-C3 | `BC₂(S₄) ≃+ (ℤ/2)³` desde la definición | PROVED-Lean | `SNFCert/BC/BC2S4.lean:79` `BC2_S4`; C7 (etapa del kernel 350 s / 8 GB; R1 la baja de 247 a 136 s generándola en 6 partes — medidas en contenedores distintos) | ídem | V14 |
| RT-C4 | Los conjuntos de símbolos de Lean = oráculo de Julia (S₃ n=2,3; C₃; S₄; C₂×S₃) | COMPUTED (intérprete de Lean, no kernel, según C8 §9) | `scripts/run_symbol_tests.sh`; C2 | diff de multiconjuntos | V7 (versión Python del mismo diff: "EQUAL" para 5 configuraciones) |
| RT-C5 | Python independiente (C8, escrito solo desde la spec): mismos símbolos y **mismo retículo HNF** de relaciones que Lean en 19 configuraciones; cokernels de los 8 renglones de la spec | COMPUTED | `scripts/audit_bc_py.py`, C8 §3 | Hermite normal form | V7 (los 8 renglones) |
| RT-C6 | C9-T1: normalizar/borrar filas no cambia el retículo: `rowLattice_dropTrivialRows`, `BCModel.equivRaw` | PROVED-Lean | `SNFCert/PresentedLattice.lean:184`, `SNFCert/BC/Clean.lean:41` | build (C9) | V14 |
| RT-C7 | C9-T2: el retículo de relaciones es el generado por relaciones *declarativas* cuantificadas: `lattice_decl`, `BCModel.equivDecl` | PROVED-Lean | `SNFCert/BC/Declarative.lean:363,374` | build (C9) | V14 |
| RT-C8 | C9-T3: condición lateral de (B2) ("`b_k ∈ ⟨δ⟩`" ⇔ "`β\|_{ker δ}` tiene un cero") para todo grupo dado por `GroupEnum`: `side_condition_iff`, `equivDeclP` | PROVED-Lean | `SNFCert/BC/SymbolFacts.lean:423,491`; `SideCondition.lean:436` | build (C9) | V14 |
| RT-C16 | `BC₂(A₅) ≃+ (ℤ/2)³` **desde la definición** (`BCModel 2 a5E`, 60 elementos, 59 subgrupos, 209 símbolos, matriz propia 2939×209, no la 45×26 de Julia) | PROVED-Lean (según R9: `lake build SNFCert.BC.BC2A5` verde; R9 **no** hizo `lake build` de todo el proyecto) | `SNFCert/BC/BC2A5.lean:74` `BC2_A5`; `SNFCert/BC/Fast.lean`; `StageF/A5/*` | MEASURED por R9 en tu Mac con 4–5 sesiones más: 791 CPU-s en 26 módulos (≈583 sobre el piso de importación de ≈8 s/módulo); S₄ con los enunciados originales 192.7 → 52.7 CPU-s. Memoria: dos módulos sobre 6 GB (9.3 y ≈7.7 GB). La lista final de filas es el mismo **conjunto**, no la misma lista (`StageF.A5.rows_mem` + C9) | V16 |
| RT-C17 | F4: `#bc_cert group "g" n 2 cert "c" as T` y `#bc_auto group "g" n 2 [via julia\|python] as T`: el grupo viene de un archivo `GROUP 1`, la matriz de relaciones la **recalcula el kernel** a partir de la tabla (`A = relationRows`); Julia/Python solo dan `U,V,D,…` | PROVED-Lean (según F4) | `SNFCert/Lib/BCCert.lean` `bc_table_sparse`, `bc_table_dense`; `SNFCert/Lib/BCAuto.lean`; `TRUST.md` §3b | MEASURED (F4, una corrida): C₃ 0.08 s, S₃ 0.6 s, D₅ 3 s, A₄ 6 s, C₂×S₃ 15 s, D₈ 98 s (14 GB); D₁₀ y S₄: el kernel falla con `deep recursion`. **Límite genérico: orden ≈ 12–16** | V16 |
| RT-C9 | **Lo que sigue abierto** en la definición (corregido el 6 nov; antes decía «no probado: subgrupos, chars, orden»): completitud de `subgroups` y de `chars` **ya está probada en general** (B4: RT-I7; B3: RT-I3). Sigue abierto: (a) lectura spec = paper y lectura de R7 = paper; (b) independencia de la *matriz*/certificado respecto del orden de `GroupEnum` (solo hay isomorfismo abstracto, RT-I10); (c) que la tabla de un archivo externo sea el grupo pretendido | abierto | `docs/design/project_map.md` §2; `TRUST.md` §4 gaps 1–3; `B6c_assembly.md` «What the final theorem does NOT cover» | – | V1 cubre solo la parte «(4.2)/(V)/(O)/(C) del paper = REVIEW» |
| RT-C10 | Tres rutas coinciden: la matriz Teorema 5.2 de Julia y `BCModel` presentan grupos isomorfos (S₃, S₄, C₂×S₃) | PROVED-Lean (como grupos abstractos, no vía Ψ) | `SNFCert/Roadmap/Thm52Cross.lean:41,48,55`; R4 §1 | build (R4) | V14 |
| RT-C11 | Isomorfismo explícito Ψ-inducido `Coker(10×7 Teo. 5.2) ≃+ BCModel 2 s3E` | PROVED-Lean | `SNFCert/Roadmap/PsiS3.lean:63`; R4 §4 | build (R4) | V14 |
| RT-C12 | Möbius sobre posets finitos: `phi_psi`, `psi_phi`; Weisner = Lema 2.1: `weisner_inf`, `lemma_2_1`, `lemma_2_1'`; `mu_map` | PROVED-Lean | `SNFCert/Roadmap/Mobius.lean:76,88,164,189,199,218` | build (R4) | V14; V1 (enunciado del Lema 2.1 del paper) |
| RT-C13 | Teorema 5.2 (contenido): `Ψ∘Φ=Φ∘Ψ=Id`, `Ψ(R_BC)⊆R_BC′`, `Φ(R_BC′)⊆R_BC` como retículos, 17 pares `(G,n)`; con controles negativos (Θ₂ errónea falla) | COMPUTED | `scripts/r4_psi_check.py`; R4 §5.1 | Python | — |
| RT-C14 | Teorema 5.2 ⇔ definición directa en 63/63 casos `(G,n)`, `\|G\| ≤ 24`, 37 grupos más allá de la spec | COMPUTED | `scripts/test_bc52.py`, R3 §3(c) | dos programas independientes | V2 (185 checks, 0 fallos) |
| RT-C15 | El signo de Θ₂ está validado contra Teorema 5.2 en C₃×C₃, C₂×C₄, C₂×C₂, C₂×C₆ (n=2,3) | COMPUTED en Julia, **sin log en el repo** | `scripts/theta_check.jl`; NOTES.md | — | **NO VERIFICADO** (Julia no disponible; C6 nota que no hay log). Cubierto parcialmente por RT-C13 y por el hallazgo F1 del informe C8 (Python) |

## D. Valores de `BC_n(G)`: reproducción del paper y valores nuevos

Todos COMPUTED por `scripts/bc52.py` (Teorema 5.2, Python puro), validado con 185 checks. Comparados por mí contra el texto del PDF [PDF §4, §6].

| id | `G`, `n` | valor calculado | paper [PDF] | coincide | mi comprobación |
|---|---|---|---|---|---|
| RT-D1 | C₃, 2 / S₃, 2 | ℤ / ℤ/2 | §4: "BC₂(S₃)=ℤ/2, BC₂(C₃)=ℤ" | sí | V1, V3 |
| RT-D2 | S₄, 2; S₅, 2; S₆, 2,3 | (ℤ/2)³; (ℤ/2)⁶×ℤ/4; (ℤ/2)³¹×(ℤ/4)³×ℤ/8 y (ℤ/2)⁵×ℤ/4 | tabla §6.3 (mismos valores; BC₃(S₃..S₅)=0) | sí | V3, V4 |
| RT-D3 | A₅, n≥2 | (ℤ/2)³, BC₃=0 | §6.4 | sí | V3 |
| RT-D4 | A₆ | (ℤ/2)⁷×ℤ/4×ℤ; BC₃=ℤ/2×ℤ; BC₄=0 | §6.4 | sí | V4 |
| RT-D5 | PSL(2,7) | (ℤ/2)³×ℤ; BC₃=ℤ/2; BC₄=0 | §6.4 | sí | V4 |
| RT-D6 | ASL(2,3) | (ℤ/2)⁷×ℤ¹³; BC₃=ℤ/2×ℤ; BC₄=0 | §6.4 | sí | V4 |
| RT-D7 | D₄ (orden 8) | BC₂=(ℤ/2)³ | §6.2 | sí | V5 |
| RT-D8 | He₃ | BC₂=ℤ²⁶, BC₃=ℤ⁴ | §6.2 | sí | V5 |
| RT-D9 | He₅ | BC₂=ℤ¹²⁴, BC₃=(ℤ/2)³⁶×ℤ³⁶ | §6.2 | sí | V5 |
| RT-D10 | C₂×S₃ | (ℤ/2)⁵×ℤ/4 | §6.5 | sí | V3, V9 |
| RT-D11 | D_p, p=5,7,11,13 | `ℤ^{(p−5)(p−7)/24} × (ℤ/2)^{(p−3)/2} × ℤ/((p²−1)/12)` | fórmula §6.2 | sí | V6 |
| RT-D12 | Valores **solo en las notas/Julia** (no en el paper): BC₂(S₉), BC₄(S₈)=(ℤ/2)²³, A₈, PSL₂(𝔽₈), M₁₁ | READ (notas `06`, `REPORT.md` de Julia) | no están | — | **NO VERIFICADO** (`bc52.py` no llega a \|G\|≥5040; R3 §2). PSL₂(𝔽₈) y He₇ sí los reproduce R3 (notas `03` §7) |
| RT-D13 | Datos nuevos: `data/bc_table.csv` con 256 nombres de grupo (n=1,2 todos; n=3: 239; n=4: 155; n=5: 97). `not_reached` = "no llegué", **nunca** cero | COMPUTED | R3 §4 | `bc52.py` | V10 (usé el CSV) |
| RT-D14 | Nuevos de R3: `BC₄(He₅)=(ℤ/2)¹²`; `BC₄(C_N)≠0` para N∈{16,20,22,24,…,30} y `=0` para 17,18,19,21,23 | COMPUTED | R3 §9 | — | — |

## E. Resultados demostrados a mano (informes R3/R5/R4), no en Lean

| id | enunciado | estado | dónde | cómo se comprobó | mi comprobación |
|---|---|---|---|---|---|
| RT-E1 | `BC_n(D_p) ≅ B_n(ℤ/p)/(−1)` para `n≥2`, `p` impar primo (dado Teorema 5.2 + Lema 5.1) | PROVED-papel | R5 §3.1 Teo. 1 | prueba: subgrupos abelianos de `D_p`, `B_n(ℤ/2)=0`, acción de `±1`. Chequeo `audit_bc_py.py coker D5 2` | consistente con V6 (D₅: (ℤ/2)²) |
| RT-E2 | `B_n((ℤ/2)^r) = 0` para `n>r` ⇒ `cd((ℤ/2)^r) ≤ r`; solo (D),(V),(B) | PROVED-papel | R5 §4 Teo. 2 | inducción sobre el menor subconjunto de suma cero | V12 (r=2: B₃=0; r=3: B₄=0; y B_r≠0) |
| RT-E3 | `2·z_u = 0` en `BC₂(D_p)`; funcionales impares `φ_h`: `rank B₂(ℤ/p) ≥ rank Q + (p−1)/2` | PROVED-papel | R5 §3.2 Lemas 3.2, 3.3 | prueba corta | — |
| RT-E4 | `rank BC₁(G) = Σ_{g≠1} #{H′ ≥ ⟨g⟩}` (G abeliano); `B₁(H)=ℤ^{φ(\|H\|)}` si H cíclico, `0` si no | PROVED-papel (+ COMPUTED en 116 grupos) | R3 §8 | prueba corta + CSV | — |
| RT-E5 | Reducción para `r=n=2` del problema del módulo `GL₂(𝔽_p)`: multiplicidad de `I(χ₁,χ₂)` = `dim S(χ,ε)`; `S(χ,+1) ≅ Hom(B₂(ℤ/p),ℂ)^χ`; `B₂(𝔽_p²)_U ≅ M_ord^{(p−1)/2}` | PROVED-papel (+ consistencia COMPUTED en p=5,7,11,13) | R5 §6.3, §6.5b Teo. 6.3, Props. 6.4, 6.6, 6.7 | Peter–Weyl y Borel dan lo mismo para 21+55+78+10 pares | — |
| RT-E6 | Dihedral: la fórmula del paper se sigue de S1–S5 (condicional) | PROVED-papel (condicional) | R5 §3.5 Prop. 3.4 | S1–S5 se cumplen p=5…29 (COMPUTED) | — |
| RT-E7 | Lema B (`b\|_{ker δ}=0 ⇔ b∈⟨δ⟩`) por dualidad de Pontryagin; versión abstracta | **ahora en Lean**: `lemmaB` (R7), versión abstracta para `Circle` (RT-I1); y para el modelo RT-C8 | R4 §6.2 | — | — |
| RT-E8 | En `B_n(𝔽_p^n)` los generadores son las bases no ordenadas; sistema cuadrado para `n=2` | PROVED-papel | R5 §6.2 | — | — |

## F. Fórmulas y conjeturas numéricas (matemática "abierta")

| id | enunciado | estado | dónde | evidencia | mi comprobación |
|---|---|---|---|---|---|
| RT-F1 | Fórmula del paper para `BC₂(D_p)` válida para los 28 primos 5≤p≤113 (Julia: p≤23, 31, 101); estructura: `ℤ/((p²−1)/12)` generado por `(0,1)` | COMPUTED | R3 §6, R5 §3.4 (Smith exactos p≤31) | — | V6 (p=5,7,11,13) |
| RT-F2 | `rank B₂(ℤ/p) = (p²+23)/24 = (p−1)/2 + (p−5)(p−7)/24`; exacto p≤31, cota superior p≤139 | COMPUTED | R5 §3.3; R3 §6 (p≤211) | — | V11 (p=5…13: rangos 2,3,6,8) |
| RT-F3 | La parte impar de `tors B₂(ℤ/p)` es cíclica de orden la parte impar de `(p²−1)/24` (p≤211); la parte 2 es irregular | CONJECTURE | R3 §6 item 2–3; R5 §3.4 | 41 primos | V11 (p=5…13 torsión: 0, ℤ/2, ℤ/5, ℤ/7 = (p²−1)/24) |
| RT-F4 | `rank B₂(ℤ/N) = g(X₁(N)) + c(N) − φ(N)/2 − δ(N)` (N=5…130) y variantes `B2q`, `XD` (subgrupos Δ ≤ 𝔽_p^×, p≤61) | CONJECTURE | R3 §9 | 126 + 97 casos; fórmulas de género escritas de memoria | — |
| RT-F5 | `rank B₃(ℤ/p) = g(X₁(p))` para 11≤p≤47 **salvo p=43** (rango 58 = g+1, comprobado de tres formas); R5: 5≤p≤37 | CONJECTURE / observación | R3 §6.6; R5 §7 | — | — |
| RT-F6 | `B₄(ℤ/p) ≠ 0` para p=29 (ℤ/2), 37 (ℤ/2), 41 ((ℤ/2)³), 43 (ℤ); `=0` para 7…23, 31, 47. Refuta "β(ℤ/p)=3 ∀p≥7" | COMPUTED | R5 §4, §5.2b | Smith exactos | — |
| RT-F7 | Conjetura 4.2 **literal entera** falla en 8 nombres de grupo = 7 tipos de isomorfía (C₃, S₃, C₇, D₇, C₇⋊C₃, AGL(1,7), PSL₂(7)), todos con `a(G)∈{3,7}`; ninguna violación de `⌈log₂ a⌉` ni de `⌊log₂(a+1)⌋` en 256 grupos | COMPUTED | R3 §5; R5 §5 | CSV | **V10: reproducido exactamente** (8 nombres, 0 y 0) |
| RT-F8 | Cota racional `cd_ℚ ≤ log₃\|H\|+1`: sin violaciones; justa en `ℤ/3, ℤ/9, ℤ/27, (ℤ/3)², (ℤ/3)³, ℤ/3×ℤ/9` (cotas inferiores para 27) | COMPUTED (+ lecturas) | R5 §5.3 C-2; R3 §5 | — | — |
| RT-F9 | `rank B₂(𝔽_p²) = (p−1)(p³+6p²−p+6)/24`, torsión `(ℤ/(p(p²−1)/24))^{(p−1)/2}`; p=3…37 (31, 37 *predichos antes de calcular*) | COMPUTED → CONJECTURE (p≥41) | R5 §6.4 | `fp2.py` | V13 (p=3,5,7: rangos 7,46,159; torsión ℤ/5², ℤ/14³) |
| RT-F10 | `mult(St⊗χ en B₂(𝔽_p²)⊗ℂ) = g(X₀(p)) + [χ impar]` para 3≤p≤61; resuelve la pregunta abierta del informe de Julia en p=19 | COMPUTED | R5 §6.3 Cor. 6.5, `glmult_scan.out` | dos rutas (Peter–Weyl y Borel) coinciden | — |
| RT-F11 | `B₃(𝔽₃³)⊗ℂ ≅ (St⊗sgn∘det) ⊕ π₃₉` (66 = 27 + 39) | COMPUTED | R5 §6.5 | `glident.py 3 3` | — |
| RT-F12 | `M_ord ≅ ℤ^{(p²+23)/12+p−2} ⊕ ℤ/((p²−1)/24)` (p=5…31), cíclica | COMPUTED | R5 §6.5b | Smith exactos | — |
| RT-F13 | Cota de Prop. 4.1 (`ℓ+a−1`) nunca ajustada: razón mediana ≈ 5.7 en 122 grupos acotados | COMPUTED | R3 §7 | — | — |

## G. Representaciones modulares: certificados (R6) y Lean

| id | enunciado | estado | dónde | cómo se comprobó | mi comprobación |
|---|---|---|---|---|---|
| RT-G1 | El modelo `scripts/modcert/bn.py` de `B_n(𝔽_p^r)` reproduce unos 20 números del `REPORT.md` de Julia (p hasta 23) y la fórmula (6.1) | COMPUTED | R6 §2 | `test_validate_bn` (12 tests) | — (V8 re-chequea los certificados, no la validación) |
| RT-G2 | Certificado A (la acción de `GL_r(𝔽_p)` desciende): 7 certificados hasta `(p,r,n)=(2,4,4)`, `(7,2,2)` | COMPUTED + PROVED-Lean (soundness general) | R6 §4.1; `SNFCert/Modular/Action.lean:77` `actionEquiv` | `check_all` | **V8** (20/20 archivos OK) |
| RT-G3 | Certificado B: series de composición con Norton por factor: p=2 irreducible (dim 2, 8, 64); p=3,r=n=2: factores 2,2,3 (mod 3) y 3,4 (mod 73); p=5: 16 factores (mod 5), 6,6,6,6,6,5,6,5 (mod 241) | COMPUTED (solo dimensiones) | R6 §4.2 | `cert_b.check` | **V8** |
| RT-G4 | Criterio de Norton, sobre cualquier cuerpo | PROVED-Lean (prueba propia de R6, ver glosario) | `SNFCert/Modular/Norton.lean:50` `norton` | build (R6) | V14 |
| RT-G5 | `B_n(𝔽₂^n)⊗𝔽₂ ≅ St₂` para `n=2,3,4` (iso explícito + órbita de `U`) | COMPUTED (certificado verificado en Python) | R6 §4.3 | `check_all` | **V8** |
| RT-G6 | `B₃(𝔽₃²)⊗𝔽₃ ≅ St⊗det` y `B₄(𝔽₃³)⊗𝔽₃ ≅ St⊗det`, no `≅ St` | COMPUTED (certificado + traza) | R6 §0.5, §4.3 | `certSt_p3_*`, `trace_distinguish` | **V8** (certificados); traza no re-ejecutada |
| RT-G7 | `B₂(𝔽₃²)⊗ℂ ≅ (St⊗sgn∘det) ⊕ Ind_B^G(1⊗sgn)`, grados 3+4, sobre los 48 elementos | COMPUTED (aritmética racional exacta) | R6 §4.4 | `python3 -m scripts.modcert.chars` | **V15**: con la torsión por `sgn` `χ_M = ψ₁+ψ₂` en todo `G` y `⟨χ_M,χ_M⟩=2`; sin torsión falla (control negativo) |
| RT-G8 | Tabla de evidencia: `B_n(𝔽_p^r)⊗𝔽_p` es U-libre (⇒ proyectivo) justo en los casos tipo Steinberg `(2,r,r)`, `(3,2,3)`, `(3,3,4)`; para p=5,7 la dimensión no es divisible por `\|G\|_p` | COMPUTED; "proyectivo ⇔ U-libre" es teoría estándar no releída | R6 §6 | `evidence_table.txt` | — |
| RT-G9 | Q1: `B_{r+p−2}(𝔽_p^r)⊗𝔽_p ≅ St⊗det^{p−2}` para p∈{2,3}; **falla para p=5** | CONJECTURE | R6 §6 | datos p=2 (r=2,3,4), p=3 (r=2,3) | — |
| RT-G10 | Lo que Lean **no** prueba aquí: que `R` de Python sea la matriz de `B_n(𝔽_p^r)` (T1/T4); que los factores sean irreducibles en Lean (Norton no está enchufado a una matriz); que los generadores generen `GL_r(𝔽_p)`; que `B_n(𝔽₂^n)` sea elemental abeliano (T7, solo medido) | abierto | R6 §1, §7 | — | — |
| RT-G11 | R8: Norton **enchufado a matrices explícitas**: `norton_mat`; instancias del kernel: `M⊗𝔽₂` irreducible para `(p,r,n)=(2,2,2)` (`module_irreducible`), y los 3 factores (dim 2, 2, 3) de `M⊗𝔽₃` para `(3,2,2)` irreducibles (`irreducible_factor0/1/2`) con cada paso de la cadena maximal (`chain_step_maximal`); isomorfías `Φ X_k = model(g_k) Φ` re-chequeadas por el kernel para p=3. Identificación completa de factores (p=3, 5; Brauer) en Python | PROVED-Lean (instancias pequeñas, según R8: `lake build` completo verde 4 min 55 s) + COMPUTED (Python) | `SNFCert/Modular/NortonMat.lean`, `NortonChain.lean`, `AuditR8.lean`; R8 §0–2 | Sigue sin probarse en Lean: que `R` de Python sea `B_n(𝔽_p^r)`; que los generadores generen `GL_r(𝔽_p)`; la instancia `(3,2,3)` (312×128) no elaboró (R8 §1.4). Esto **corrige** el "no está enchufado" de RT-G4/G10 | V16 (existe) |

## H. Auditorías y resultados negativos

| id | enunciado | estado | dónde | mi comprobación |
|---|---|---|---|---|
| RT-H1 | C5: no hay bug de soundness; las debilidades son de *significado* (A↔BC_n(G), `S3/S4` sin fuente en el repo → ya añadida `certs/snf_certificates.txt`, formas repetidas a mano) | AUDIT (rojo) | C5 §0 | V9 (re-parseo independiente de 6 certificados) |
| RT-H2 | C8: sin desacuerdo entre Lean, Python y Julia; **F1** (MEDIO): Θ₂ invisible a los cokernels de la tabla; **F2**: agujero `colOf`; **F3**: (V) por posiciones fijado solo por el oráculo | AUDIT | C8 §7 | V1 (el texto de (4.2) y del §6.5 sí está en el PDF); ver `open_questions.md` |
| RT-H3 | R4: 16 erratas/lagunas en el paper (4 de severidad A: E1 (B) impreso, E2 lista del Lema 5.1, E3 lectura de (V), E8 Conj. 4.2 literal) | READ + DERIVED | R4 §6.2 | V1 confirma el texto de E1 (la (B) del §3 dice "para todo β"), E8 (BC₂(C₃)=ℤ impreso en p.8), E9 (etiquetas (B2)/(B2′) del Teo. 5.2) y E15 (`A₅=⟨(1,2,3)(3,4,5)⟩` sin coma) |
| RT-H4 | R2: 25/25 comprobaciones `bc` de `validate.jl` reproducidas sin OSCAR; 6 parches (S₉ n=2: 171 s → 36 s); sin resultado erróneo; OSCAR **no instalable** en la nube (política de red) | MEASURED | R2 §0 | — |
| RT-H5 | C3: `hex` compila con nuestra toolchain, su `smith` y `checkSmithList` aceptan nuestros certificados, `SmithQuotient` ⇒ nuestro Teorema 2 (caso rango completo) **probado en Lean** en el proyecto sonda; ≈3.3× más rápido que el checker denso de entonces, pero denso | MEASURED + PROVED-Lean (en `experiments/hexprobe/`, **fuera** del build principal) | C3 §0 | — |
| RT-H6 | R1: estimaciones de escala `BC₂(A₅)` desde la definición ≈ 1–1.5 h de kernel, `BC₂(S₅)` ≈ un día | CONJECTURE (ajuste potencial con dos puntos). **Superada para A₅ por RT-C16 (791 CPU-s medidos en 26 módulos)**; S₅ sigue sin intentarse (R9 la extrapola 5–8× A₅ en trozos, CONJECTURE) | R1 §0.8; R9 §0, §5 | — |
| RT-H7 | Auditoría independiente GPT/Codex (otra IA; sus etiquetas READ/MEASURED/NOT DONE, **no re-verificadas** por nosotros): no encontró vía a un enunciado falso en los verificadores; 36 ataques a `#snf_cert` (15 aceptados, 21 rechazados, 0 timeouts). Hallazgos de *significado*: la matriz la decide el archivo (→ L6 `target`), cadena de Smith no obligatoria (→ `strict`), caché envenenada (→ A2), `IsGroupTab` no identifica un grupo con nombre, `bc_of_check` no da completitud/independencia, **`BCModel 0 E` es trivial pero el paper tiene `BC₀(G)=ℤ`** (alcance `n≥1`). Leyó (C),(V),(4.1),(4.2) y el signo de Θ₂ contra el paper §4 sin discrepancia para `n≥1` | AUDIT | `docs/reports/GPT_audit_library.md` (español) | V16 solo comprueba que el informe existe y lo que dice su resumen; los números son suyos |
| RT-H8 | 2.ª auditoría Codex (otra IA; **no** re-verificada; su sandbox no pudo escribir `report.md`, el texto es su mensaje final; revisó `fb24192`, alcance B1–B4, L6, A2, A5): sin ruptura de soundness; hallazgos: el *timeout* de A2 no cubre los *pipes*, el gate downstream podía ocultar un build fallido, `target` puede aportar axiomas (también `sorry`), A2 publica un archivo mutable, mensajes fijados de test desactualizados, B4 sobreafirmaba independencia de listas respecto del orden, celdas de TRUST §3d por corregir. Su lectura matemática de B1–B4 y L6 no encontró errores | AUDIT | `docs/reports/GPT_audit_round2.md` (español); respuesta en A6 (RT-A13) | V17 solo comprueba que el informe existe y su encabezado |

---

## I. Teoría abstracta: Teorema 5.2, dualidad de Pontryagin y puentes al modelo (R7, B1, B2, B3, B4, B6a–B6c)

Todas las filas: **PROVED-Lean según el informe de la tarea** (archivo compila, axiomas `propext, Classical.choice, Quot.sound`, sin `sorry`) y el nombre existe en `master` (V16; V17 para RT-I7 a RT-I10). Las definiciones `Sym`, `IsChr`, `relBC` son del estilo `REVIEW:` (las escribió la IA; las debes leer).

| id | enunciado | estado | dónde | alcance / qué NO dice |
|---|---|---|---|---|
| RT-I1 | **Teorema 5.2 (primera mitad) para la definición abstracta** (`H` subgrupo de Mathlib, `β` multiconjunto de funciones `G → Circle`): `Ψ∘Φ = Φ∘Ψ = id` (`Psi_Phi`, `Phi_Psi`); Lema B `b\|_{ker δ}=0 ⇔ b∈⟨δ⟩` (`lemmaB`); `Ψ`,`Φ` llevan relaciones a relaciones (`Psi_maps_rel`, `Phi_maps_rel`, con Weisner = `lemma_2_1`); `theorem52_core` (sin (C)) y `theorem52 : FreeSym ⧸ relBC true ≃ₗ[ℤ] FreeSym ⧸ relBC false` para `G` con `Fintype (Subgroup G)`; `BCprime_decomp` (descomposición por clases `[H,Y]`) | PROVED-Lean | `SNFCert/Roadmap/Thm52Sym.lean`, `LemmaB.lean`, `Thm52Rel.lean`, `Thm52Conj.lean`, `Thm52Decomp.lean`; R7 §2 | Es sobre la definición **abstracta**; no dice nada de `BCModel` ni de las matrices de Julia por sí solo. Faltan L11 (Lema 5.1, `B_n(H)`) y L12 (matriz de bloques de Julia). R7 encontró que el análisis de casos del paper para `Ψ` solo trata el caso con `β₁\|,β₂\|,β\|` sin ceros (hallazgo de la IA, PROVED en Lean como `b2_term`; tú debes contrastarlo con el paper) |
| RT-I2 | **B1 (Pontryagin)**: para `H` finito conmutativo, "núcleo común de `S` trivial ⇔ `S` genera `Hom(H,Circle)`" (`commonKernel_trivial_iff_closure_eq_top`, `gen_iff_closure_eq_top`); `\|Hom(H,Circle)\|=\|H\|` (`natCard_hom_circle`); cada `Sym` cumple el literal "β genera `H^∨`" (`Sym.generates`, y recíproco `Sym.gen_of_generates`) | PROVED-Lean | `SNFCert/Roadmap/Pontryagin.lean`; B1 | `Finite H` es hipótesis; "genera" = como grupo. B1 por sí solo **no** conecta con `GTab.generates` del modelo; esa conexión es `generates_iff` de B6a (RT-I8) |
| RT-I3 | **B3 (caracteres)**: para la tabla de **cualquier** `GroupEnum` y cualquier subgrupo `H` de la lista, `χ ↦ ζ_D^χ` (`toCircle`) es un carácter (`toCircle_isChr`), inyectiva (`toCircle_injective`) y **sobreyectiva**: todo carácter abstracto es de `T.chars` (`toCircle_surjective`; junto, `chars_bridge`); para `H` abeliano hay exactamente `\|H\|` (`card_chars_eq_length`); `S₃`, `C₃`: sin repetidos y `\|H\|` caracteres por `decide +kernel` | PROVED-Lean | `SNFCert/Roadmap/CharBridge.lean`; B3 | Es para un `H` dado: la completitud de la lista de subgrupos es B4 (RT-I7, ya en `master`). La identificación `ℤ/D ≅ μ_D` depende de la elección `ζ_D=exp(2πi/D)`. La restricción/conjugación de caracteres, que B3 dejaba para B6, quedó cubierta por B6b (RT-I9) |
| RT-I4 | **B2 (puente S₃)**: los 11 símbolos del modelo ↔ los símbolos abstractos (`φ_inj`, `sym_eq_phi`, `φeq`), los dos retículos de relaciones coinciden (`map_relBC_eq`), `bridge_S3 : FreeSym S₃ 2 ⧸ relBC true ≃+ BCModel 2 s3E` y `BC2_S3_abstract`, `BCprime2_S3_abstract` (`≃+ ZMod 2`) | PROVED-Lean | `SNFCert/Roadmap/BridgeS3.lean` (≈775 líneas); B2 | Solo `S₃`, `n=2`, la enumeración `s3E`. En el argumento `Θ₂ = 0` (minimalidad de `H`) y `rest = 0` (`\|β\|≤2`), ambos falsos en general. La capa hasta el paper es ahora: (definición abstracta de R7 que **tú** lees) → `bridge_S3` → `BC2_S3` → ℤ/2. Desde B6c es un caso particular de RT-I10 (`bridge_general_S3` tiene literalmente el enunciado de `bridge_S3`) |
| RT-I5 | **Estado de la lista de pendientes de la pista B** (reescrita el 6 nov; el 5 nov decía «B4, B5, B6 abiertos»): B4 **HECHO** (RT-I7), B6 **HECHO en general** (RT-I8–I10), B5 **HECHO solo como isomorfismo abstracto** (`BCModel_enum_independent`). **Abiertos**: L11 (Lema 5.1, `B_n(H)`) y L12 (matriz de bloques de Julia); independencia de la matriz respecto del orden; lectura de R7 contra el paper | abierto | `docs/design/next_steps.md` §2; `B6c_assembly.md` | – | – |
| RT-I6 | `S₃` y `n=2`: Teorema 5.2 sobre `S₃` es trivial (`S3_Psi_eq_id`, `S3_Phi_eq_id`, `S3_relCore_eq`): `Θ₂=0` | PROVED-Lean | `SNFCert/Roadmap/Thm52S3.lean` | sanity check, no es evidencia de Θ₂ (ver F1 de C8) |
| RT-I7 | **B4 (subgrupos)**: para la tabla de **cualquier** `GroupEnum`, todo `Subgroup G` de Mathlib está representado en `T.subgroups` (`subgroups_complete`); con B3, `mem_subgroups_iff` y `natCard_subgroup_eq_length`; `lexLt` es orden total estricto (`lexLt_asymm/trans/tricho`) | PROVED-Lean | `SNFCert/Roadmap/SubgroupBridge.lean`; `docs/reports/B4_subgroups.md` | El **conjunto de listas de índices** depende de la enumeración (C₃: `[[0],[0,1,2]]` frente a `[[0,1,2],[2]]`, hallazgo de la 2.ª auditoría Codex, recogido en A6); lo independiente es el conjunto de subgrupos representados tras transportar índices. Faltaba transportar `conjSub`/`cent`/`restrictChr`/`csub` (B4 lo dejó para B6) |
| RT-I8 | **B6a (símbolos)**: para todo `GroupEnum E` y todo `n`, biyección `symbolsEquiv : {s // s ∈ E.tab.symbols n} ≃ Thm52.Sym G n`, `symbols_nodup`, `card_symbols`; la prueba de generación del modelo coincide con `Sym.gen` (`generates_iff`, usa B1) | PROVED-Lean | `SNFCert/Roadmap/SymBridge.lean`, `SymBridge2.lean`, `SymBridgeS3.lean`; `B6a_symbols.md` | Sin hipótesis sobre `n` ni `G`: para `n = 0` ambos lados son vacíos |
| RT-I9 | **B6b (relaciones)**: `colEquiv : FreeSym G n ≃ₗ[ℤ] (Fin #symbols → ℤ)`; (V) (`V_model_to_abs`, `V_abs_to_model`), (4.1) (`eq_model_to_abs`, `eq_abs_to_model`), (4.2) sin Θ₂ (`B2_model_to_abs`, `B2_abs_to_model`), (C) (`relC_bridge`), término Θ₂ (`theta_row_eq`), en ambas direcciones y por generador | PROVED-Lean | `SNFCert/Roadmap/RelBridge*.lean`; `B6b1_relations.md`, `B6b2_conj_theta.md` | Son enunciados por generador; el ensamblaje con `dropTrivialRows` es B6c |
| RT-I10 | **B6c (puente general)**: `map_relBC_eq_rowSpan`; `abstractEquivGeneral E n : FreeSym G n ⧸ relBC true ≃ₗ[ℤ] BCModel n E`; **`bridge_general : Nonempty ((FreeSym G n ⧸ relBC true) ≃+ BCModel n E)`** para todo `E : GroupEnum G` y todo `n`; `bridge_general_prime` (con `theorem52`: `BCModel ≃+ FreeSym ⧸ relBC false`); `abstract_of_model`, `abstract_prime_of_model` (todo isomorfismo certificado del modelo pasa al `BC_n(G)` abstracto y a `BC′_n(G)`); `BCModel_enum_independent`; S₃: `bridge_general_S3`, `BC2_S3_abstract_general`, `BCprime2_S3_abstract_general` (ℤ/2), `colEquiv_phi` | PROVED-Lean | `SNFCert/Roadmap/RelBridgeOrd.lean`, `RelBridgeAssembly.lean`, `BridgeGeneral.lean`; `docs/reports/B6c_assembly.md` | **No cubre** (de ese informe y `TRUST.md` §4 gap 3): R7 = paper (lectura tuya); `theorem52` es un enunciado de R7; el teorema habla del tipo `G` de Lean del `GroupEnum`; `n = 0` es cierto pero no es sobre el artículo; los certificados exportados `Data/*.lean` y las instancias `*_group` se atan al modelo por sus propios chequeos, no por este teorema; la independencia del orden es solo del *grupo*, no de la matriz |
| RT-I11 | Qué se auditó del puente: la 2.ª auditoría Codex (RT-H8) revisó B1–B4, L6, A2, A5 en el commit `fb24192`; **B6a–B6c son posteriores y no tienen auditoría por otra IA en el repo**. Evidencia de B6c: su informe y el gate de CI de una sesión (`project_map.md` §6) | abierto | `GPT_audit_round2.md`; `B6c_assembly.md` | – |

## Verificaciones propias (V1–V16)

Hechas el 2026-11-05 en este contenedor, sin tocar ficheros de scripts/Lean/NOTES. Comandos desde la raíz del repo (`-B` evita crear `__pycache__`).

| V | qué | comando / método | resultado |
|---|---|---|---|
| V1 | Leer el PDF del paper contra los informes | `curl -sSL https://arxiv.org/pdf/2112.12801` → 19 páginas → `pdftotext -layout` (el `abs` también responde 200). Leí §2, §3, §4, §5, §6 | Confirmado: texto de la Conjetura 4.2 ("subgrupo abeliano **maximal**", `cd ≤ log₂\|H\|`, `cd_ℚ ≤ log₃\|H\|+1`); (4.1), (4.2) con **`+Θ₂`** a la derecha, mismo `Y`, condición "algún `bᵢ ∈ ⟨b₁−b₂⟩`"; (V) = "`b₁+b₂=0` para algunos caracteres de β"; (B) de §3 "para todo β"; `BC₂(S₃)=ℤ/2, BC₂(C₃)=ℤ` (p.8); tablas §6.2–§6.5; Problema 6.1 = **estructura de anillo** |
| V2 | Suite de `bc52.py` | `python3 -B -I scripts/test_bc52.py --all` | `185 checks, 0 failures, 21s` |
| V3 | `bc52.py` en grupos chicos | `python3 -B scripts/bc52.py S3 2 3` (y S4, C2xS3, D5, A5) | ℤ/2; (ℤ/2)³; (ℤ/2)⁵×ℤ/4; (ℤ/2)²; (ℤ/2)³; todos con `BC₃=0` |
| V4 | `bc52.py` en grupos del §6.3–6.4 del paper | `bc52.py S5 2 3`, `S6 2 3`, `A6 2 3 4`, `PSL27 2 3 4`, `ASL23 2 3 4` | S₅ (ℤ/2)⁶×ℤ/4; S₆ n=2,3 = (ℤ/2)³¹×(ℤ/4)³×ℤ/8, (ℤ/2)⁵×ℤ/4; A₆ (ℤ/2)⁷×ℤ/4×ℤ, ℤ/2×ℤ, 0; PSL₂(7) (ℤ/2)³×ℤ, ℤ/2, 0; ASL₂(3) (ℤ/2)⁷×ℤ¹³, ℤ/2×ℤ, 0 — **todos iguales a la tabla impresa** |
| V5 | idem, §6.2 | `bc52.py D4 2 3`, `He3 2 3`, `He5 2 3` | D₄ (ℤ/2)³; He₃ ℤ²⁶, ℤ⁴; He₅ ℤ¹²⁴, (ℤ/2)³⁶×ℤ³⁶ — iguales al paper |
| V6 | Fórmula dihedral | `bc52.py D5/D7/D11/D13 2` vs `ℤ^{(p−5)(p−7)/24}×(ℤ/2)^{(p−3)/2}×ℤ/((p²−1)/12)` | salida de `bc52.py` (divisores elementales): (ℤ/2)²; (ℤ/2)²×ℤ/4; ℤ×(ℤ/2)⁵×ℤ/5; ℤ²×(ℤ/2)⁶×ℤ/7. La fórmula da ℤ⁰×(ℤ/2)¹×ℤ/2; ℤ⁰×(ℤ/2)²×ℤ/4; ℤ¹×(ℤ/2)⁴×ℤ/10; ℤ²×(ℤ/2)⁵×ℤ/14, que es lo mismo (ℤ/10 = ℤ/2×ℤ/5, ℤ/14 = ℤ/2×ℤ/7): coinciden |
| V7 | Definición directa independiente (C8) | `python3 -B -I scripts/audit_bc_py.py table` | 8 renglones OK (ℤ, 0, ℤ, ℤ/2, 0, (ℤ/2)², (ℤ/2)³, (ℤ/2)⁵×ℤ/4) y símbolos **EQUAL** al oráculo para 5 de ellos |
| V8 | Verificador de certificados modulares | `python3 -B -m scripts.modcert.check_all` | `all certificates verified` (20 archivos: A×7, B×8, St×5) |
| V9 | Re-chequeo propio de 6 certificados `certs/*.txt` | `python3 -B -I docs/guide/research/verify_certs.py certs/{s5_n2,a5_n2,d5_n2,d7_n2,s6_n2,c2s3_certificate}.txt` | `U·A·V=D`, `U·Uinv=I`, `V·Vinv=I`, `D` diagonal: todos `True`; SNF propio de `A` (sin mirar `D`) = grupo leído de `D` en los 6; = valores de la tabla B |
| V10 | Conjetura 4.2 en `data/*.csv` | script ad hoc sobre `bc_table.csv` + `group_invariants.csv` | 8 violaciones literales: AGL1_7, C3, C7, D3, D7, F7_3, PSL27, S3 (`a∈{3,7}`); 0 de `⌊log₂(a+1)⌋`; 0 de `⌈log₂ a⌉` — igual a R3 §5 (R3 dice "8 grupos": son 7 tipos, `D3=S3`) |
| V11 | `B₂(ℤ/p)` | `python3 -B experiments/R5/bn.py p 2`, p=5,7,11,13 | ℤ²; ℤ³×ℤ/2; ℤ⁶×ℤ/5; ℤ⁸×ℤ/7 = rango `(p²+23)/24` y torsión `(p²−1)/24` |
| V12 | `B_n((ℤ/2)^r)` | `python3 -B experiments/R5/babel.py 2,2 3` y `2,2,2 4` | B₃((ℤ/2)²)=0, B₂=(ℤ/2)²; B₄((ℤ/2)³)=0, B₃=(ℤ/2)⁸ — coherente con RT-E2 y con la conjetura Steinberg |
| V13 | `B₂(𝔽_p²)` | `python3 -B experiments/R5/fp2.py 3 5 7` | ℤ⁷; ℤ⁴⁶×(ℤ/5)²; ℤ¹⁵⁹×(ℤ/14)³ = `(p−1)(p³+6p²−p+6)/24` y `(ℤ/(p(p²−1)/24))^{(p−1)/2}` |
| V14 | Lean: existencia y higiene (sin compilar) | `grep -n` de cada declaración citada; `grep -rnE '\b(native_decide\|sorry)\b\|^axiom '` sobre `SNFCert/` sin `Spike/`, `Toy.lean` | las ≈30 declaraciones/líneas citadas en las tablas A, B, C y G existen con ese nombre y fichero (comprobé cada `Fichero.lean:NN` citado y los nombres de `SparseInstances`, `NegativeTests`, `Sparse/Bridge`); 0 coincidencias de `sorry`/`native_decide`/`axiom ` |
| V15 | Certificado de caracteres p=3 | `python3 -B -m scripts.modcert.chars` | con `α=sign`: `χ_M = ψ₁+ψ₂` en los 48 elementos, `⟨ψ₁,ψ₁⟩=⟨ψ₂,ψ₂⟩=1`, `⟨ψ₁,ψ₂⟩=0`, `⟨χ_M,χ_M⟩=2`; con `α=trivial` falla (control negativo) |
| V16 | (D2, 2026-11-05, `master` `9d5124f`) Existencia de nombres, sin Lean | script `fq.py` (en el informe D2, §4): recorre `SNFCert/**/*.lean` siguiendo `namespace`/`end` y resuelve cada nombre citado en `paper/writeup.tex` y en las filas A10–A12, C16–C17, G11, I1–I6; `python3 -I scripts/check_tex_names.py` | 151 nombres citados en el `.tex`, 0 sin resolver. `mem_subgroups_iff` (B4) **no existía** en `9d5124f` (ya existe en `master` actual, ver V17). No se compiló nada (ni Lean ni LaTeX) |
| V17 | (Docs-B6, 2026-11-05/06, `master` `103a96d`) Existencia de los nombres nuevos, sin Lean | script de la tarea (misma lógica que `scripts/check_tex_names.py`, resuelve `namespace`/`end`) sobre `bridge_general`, `abstractEquivGeneral`, `map_relBC_eq_rowSpan`, `subgroups_complete`, `mem_subgroups_iff`, `symbolsEquiv`, `colEquiv`, `theta_b2_pos/neg`, … ; `python3 -I scripts/check_tex_names.py` | todos los nombres citados en RT-A13…RT-I11 existen; el `.tex` cita 185 nombres, 0 sin resolver. No se compiló nada (ni Lean ni LaTeX) |

**No verifiqué** (sigue en "—" o NO VERIFICADO): `lake build` y `#print axioms` (no hay Lean aquí); los tiempos de CPU/memoria (C1, C7, R1 son medidas de otras sesiones);
`theta_check.jl` (Julia); los valores de S₇…S₉, A₈, M₁₁; los resultados de R5 §6 de `glmult` hasta p=61 y las cotas hasta p=139 (los scripts existen pero tardan minutos);
la verdad de las fórmulas de género/cúspides (de memoria en R3/R5); las referencias bibliográficas externas que citan R3/R6 de memoria (Steinberg 1957, Humphreys, Parker, Holt–Rees, Benson).

Notas de coherencia entre informes (para no tropezar en la defensa):
* R3, R5 y C8 dicen que arXiv respondió 403 desde su entorno; R4, R6 y yo (hoy) pudimos leer el PDF. Los informes que no lo leyeron citan el paper a través de las notas `docs/paper_notes/`; V1 confirma lo que dicen en los puntos listados arriba.
* R5 dice que la Conjetura 4.2 literal falla "exactamente para C₃, S₃, C₇" (entre 40 abelianos + S₃); R3 amplía a 8 nombres en 256 grupos. No hay contradicción.
* R5 etiqueta como "Problema 6.1" la estructura de módulo `GL_r(𝔽_p)`; el PDF dice "estructura de anillo" (ver glosario).
* `NOTES.md` línea 9 y C8 F5 / C2 "Step E" están desactualizados (C7 ya probó S₄ y C₂×S₃): C6 lista 6 inconsistencias de este tipo.
