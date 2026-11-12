# Mapa del proyecto y estado actual (generado el 5 nov 2026, sobre `master` = `46d5d37`)

> Etiquetas: **MEDIDO** = lo conté o lo corrí al escribir esto; **LEÍDO** = de un informe o docstring del repo, no re-verificado hoy.
> Las tablas de módulos de la sección 4 se generaron con un script a partir de los archivos (`git ls-files`); el texto de las secciones 1–3 y 5–6 es mío.

Estado vigente: [STATUS.md](../STATUS.md) (12 nov). Los conteos y primeras líneas de módulos de §4–§5 son
una instantánea histórica, no un inventario exhaustivo actual; las notas siguientes corrigen el estado.

## 0. Una frase
Lean 4 + Mathlib verifica, con el kernel, certificados de forma normal de Smith (SNF) para los grupos de Burnside combinatorios `BC_n(G)` de Tschinkel–Yang–Zhang (arXiv:2112.12801), y ahora **prueba que el modelo ejecutable `BCModel n E` es isomorfo a la definición abstracta `FreeSym G n ⧸ relBC true`** para cualquier grupo finito enumerado y cualquier `n`.

Tamaño (MEDIDO, archivos versionados): 870 archivos (882 tras las fusiones del 6 nov; el conteo cambia con cada PR), 252 `.lean` con ≈ 86 000 líneas, 319 commits. La mayor parte de las líneas es **dato generado** (literales de matrices y etapas de cómputo), no matemática escrita a mano.

## 1. Qué está probado (todo con `lake build` sin `sorry`, sin `native_decide`, solo axiomas `propext`, `Classical.choice`, `Quot.sound`; gate de CI)
| bloque | resultado | dónde |
|---|---|---|
| **Teoría base** | Teorema 1: `ℤⁿ/rowspan A ≃ Π ℤ/dᵢ` si `U·A·V = D` con `U`, `V` unimodulares (certificadas por inversa entera). Teorema 2: `≃ ℤ^rango × Π ℤ/dᵢ` (parte libre y de torsión). Corrección del verificador `Certificate.check/sound`. | `Core`, `Torsion`, `Checker` |
| **Verificador disperso** | Matrices como listas de filas `(columna, valor)`; corrección del producto disperso; certificados de S₃, S₄, C₂×S₃, A₅, D₅, D₇, S₅, S₆ (S₆: 591×259, ≈ 30 s y 2 GB) | `Sparse/*`, `SparseInstances`, `Data/Sparse/*` |
| **Comandos de biblioteca** | `#snf_cert "archivo" [block …] [target <matriz>] [strict] as nombre` (el teorema habla de la matriz del archivo o de la que da el usuario; `strict` pide cadena de divisibilidad). `#bc_cert` (grupo + certificado del usuario) y `#bc_auto` (llama a un oráculo Julia/Python, valida el certificado antes de guardarlo en caché y lo vuelve a verificar con el kernel). | `Cert/*`, `Lib/BCCert`, `Lib/BCAuto`, `Lib/BCGeneric` |
| **El modelo de `BC_n(G)` desde la definición** | `BCModel n E` = grupo presentado con columnas = símbolos `(H,Y,β)` y filas = relaciones (C), (V), (B2)+Θ₂, calculadas por Lean a partir de una enumeración `E : GroupEnum G`. | `BC/Group`, `BC/Char`, `BC/Model`, `BC/Declarative`, `BC/SideCondition`, `BC/SymbolFacts` |
| **Resultados concretos desde el modelo** | `BC₂(S₃) ≃ ℤ/2`; `BC₂(S₄) ≃ (ℤ/2)³`; `BC₂(C₂×S₃) ≃ (ℤ/2)⁵ × ℤ/4`; `BC₂(A₅) ≃ (ℤ/2)³` (A₅ por la ruta rápida R9; los módulos más pesados usan ≈ 9–10 GB, la meta de 6 GB no se cumplió). | `BC/BC2S3`, `BC2S4`, `BC2C2S3`, `BC2A5`, `BC/Stage*`, `BC/Fast` |
| **Teorema 5.2 (abstracto, R7)** | Símbolos con subgrupos de Mathlib y caracteres a `Circle`; `Ψ`, `Φ`; relaciones (C), (V), (4.1), (4.2); `BC_n(G) ≃ BC′_n(G)` por inversión de Möbius; descomposición débil por clases (no Lema 5.1 ni forma fuerte de (5.2)). | `Roadmap/Thm52*`, `Mobius`, `LemmaB` |
| **Puente modelo ↔ definición abstracta, general (pista B)** | B1 dualidad de Pontryagin; B3 caracteres del modelo = `Hom(H, Circle)` (completo); B4 todo subgrupo aparece en `T.subgroups`; B6a biyección de símbolos `symbolsEquiv`; B6b (V), (B2), (C), Θ₂ coinciden fila a fila; B6c ensamblaje: **`bridge_general : BC_n(G) abstracto ≃+ BCModel n E`** para todo `GroupEnum` y todo `n`, y `bridge_general_prime` para `BC′`. | `Roadmap/Pontryagin`, `CharBridge`, `SubgroupBridge`, `SymBridge*`, `RelBridge*`, `BridgeGeneral` |
| **Puente concreto S₃** | Isomorfismo explícito entre la matriz del Teorema 5.2 de Julia (10×7) y el modelo (26×11), y `BC₂(S₃)` abstracto `≃ ℤ/2`. Cruces análogos para S₄ y C₂×S₃. | `PsiS3`, `PsiS3Data`, `BridgeS3`, `Thm52Cross` |
| **Cruces y corolarios adicionales (hecho)** | `thm52_A5_iso_BCModel`, `thm52_D5_iso_BCModel`, `thm52_D7_iso_BCModel` (D₅/D₇: tablas en `data/crossmore/`); `BC2_S4_abstract`, `BC2_C2S3_abstract`, `BC2_A5_abstract` | `SNFCert/Thm52CrossMore.lean`, `SNFCert/AbstractExamples.lean` |
| **Teoría modular (R6/R8)** | Certificados de acción y cadenas de submódulos sobre cuerpos, criterio de Norton en matrices explícitas; instancias `(2,2,2)` y `(3,2,2)`; la identificación de la matriz de Python con `B_n(𝔽_p^r)` solo tiene validación numérica. | `Modular/*` |
| **Pruebas negativas y auditorías** | El verificador rechaza certificados corrompidos; `#snf_cert`, `target`, formatos frontera, caché de `#bc_auto`; auditoría de axiomas. | `NegativeTests*`, `Cert/Test*`, `Lib/Test*`, `Axioms.lean`, `tests/` |

## 2. Qué NO hace, o no está probado (lista honesta)
* **R7 (la formalización del artículo) no está revisada por ti.** El puente prueba «modelo = formalización R7»; que R7 diga lo que dice el artículo es obligación tuya (`REVIEW:` en `Thm52Sym/Rel/Conj.lean`) y es la comparación pendiente de (4.2) contra `relB2` (`BC/Model.lean` ≈ 113–134). `theorem52` es un enunciado de R7.
* **Grupo de Lean contra grupo pretendido.** Los teoremas hablan del tipo `G` de Lean. Para grupos leídos de un archivo externo (`#bc_cert`, `#bc_auto`) nadie comprueba que la tabla sea del grupo que tienes en mente.
* **n = 0:** el teorema vale (ambos lados son triviales) pero no es un enunciado sobre el artículo; la especificación cubre arXiv v1 (dic. 2021), `H ≠ 1`, `n ≥ 1`; el sector trivial de 2024 queda fuera.
* **Independencia del orden de enumeración (B5):** solo como corolario *abstracto* (dos enumeraciones dan modelos isomorfos). **No** se afirma que la matriz ni el certificado exportado sean independientes del orden.
* **Matrices de Julia grandes ↔ modelo:** S₅/S₆ solo tienen certificados de matrices de Julia. Hay isomorfismos concretos con `BCModel` para S₃/S₄/C₂×S₃/A₅/D₅/D₇, obtenidos mediante cálculos separados; no un enlace general de matrices (faltan Lema 5.1 y forma fuerte de (5.2)). La matriz de Julia de S₃ (24×11 en el reporte original) difiere de la de Lean (26×11); `#bc_auto` calcula la SNF de la matriz que Lean produce.
* **Escala:** `#bc_cert` genérico llega a orden ≈ 12 (S₄ no entra por esa ruta); A₅ requiere la ruta especializada R9; S₅/S₆ no se calculan desde el modelo en Lean.
* **Confianza residual:** kernel, Mathlib y enunciados revisados por el estudiante. Parser y oráculos son productores no confiables; la comparación byte a byte de `.in` es código IO, no prueba. El puente general relaciona las filas del modelo con las relaciones abstractas.
* **Otros huecos:** fórmula general de `BC₂(D_p)` (los certificados `SNFCert/DpCerts/` solo cubren `Q_p` para nueve primos), resto de §6, Prop. 6.2, (6.1), anillo y unicidad de factores invariantes; ver STATUS §4.
* **Teoría de representaciones modular:** solo instancias pequeñas; la instancia `(3,2,3)` completa (312×128) fue un resultado negativo por tamaño. Pista C depende de lo que responda el profesor.
* **Escritos:** `paper/writeup.tex` (D2) se actualizó con el puente general y A6 (PR #40, 6 nov); **no se ha compilado** (no hay TeX en esta máquina; solo hay chequeos de sintaxis y de nombres) y es más largo (≈ 650 líneas) que las 3 páginas finales.
* **Dependencias de Lake de los `.cert`/`.group`:** desde A3 Lake rastrea los datos que leen `#snf_cert`/`#bc_cert`/`#bc_auto` (`input_dir`/`input_file` + `needs` de la biblioteca; ver `docs/reports/A3_lake_deps.md`); la granularidad es la biblioteca. El proyecto externo de prueba (A4) usa `require` por ruta; por URL de git no está probado.
* **Capas:** 1 violación conocida Roadmap→Examples (`BridgeS3`; A3 movió `Thm52Cross`/`PsiS3` a Examples; `scripts/layers_known.txt`).

## 3. Cómo está organizado el código (bibliotecas de Lake, `lakefile.toml`)
Capas (la comprueba `scripts/check_layers.py`): `SNFCertCore` < `SNFCertPres` < `SNFCertBC` < `SNFCertScale`; encima `SNFCertExamples`, `SNFCertResearch`, `SNFCertAudit`. Los agregados `SNFCert` (biblioteca) y `SNFCertTests` (pruebas) son los dos objetivos por defecto.
| biblioteca | contiene | propósito |
|---|---|---|
| `SNFCertCore` | `Core`, `Torsion`, `Checker`, `Sparse/*`, `Cert/{Parse,Lemmas,Target,Cmd,GroupFile}` | P1: matriz + certificado ⇒ grupo; comando `#snf_cert`. Solo depende de Mathlib. |
| `SNFCertPres` | `Presentation`, `PresentedLattice` | grupos presentados por listas de relaciones dispersas |
| `SNFCertBC` | `BC/{Group,Char,Model,…,Fast}`, `Lib/{GroupTab,BCGeneric,BCCert,BCAuto}` | P2: el modelo ejecutable `BCModel`, grupos, marco de cómputo por etapas, `#bc_cert`, `#bc_auto` |
| `SNFCertScale` | `Roadmap/*` | P3: Teorema 5.2 (BC ≅ BC′) y puente modelo ↔ definición abstracta |
| `SNFCertExamples` | `Instances*`, `SparseInstances`, `Data/*`, `BC/BC2*`, `BC/Stage*`, `Lib/Examples`, `Lib/Data/*` | instancias certificadas y datos generados; excepción conocida: `BridgeS3` (§2) |
| `SNFCertResearch` | `Modular/*`, `Spike/*`, `Toy`, `BC/Dump`, `BC/StageGenF` | investigación: certificados modulares, experimentos de la fase 0 y herramientas |
| `SNFCertAudit` | `Axioms`, `NegativeTests*`, `BC/AuditC8*`, pruebas | auditorías; las pruebas negativas entran por `SNFCertTests` |
| `SNFCertCrossMore`, `SNFCertDpCerts`, `SNFCertAbstractExamples` | cruces A₅/D₅/D₇, certificados `Q_p`, corolarios abstractos | bibliotecas adicionales sobre ejemplos; las dos primeras declaran entradas de datos |
| `SNFCertCertTests`, `SNFCertCertTestsLarge`, `SNFCertBCCmdTests` | tests de comandos, separados por datos | entradas declaradas mediante `needs` |

## 4. Todos los módulos Lean
### Módulos escritos a mano o con contenido propio (un renglón por archivo)

| archivo | líneas | qué contiene (primer comentario del archivo) |
|---|---:|---|
| `SNFCert.lean` | 81 |  |
| `Axioms.lean` | 84 | Axiom audit: expected `propext, Classical.choice, Quot.sound` only. |
| `BC/AuditC8.lean` | 79 | Task C8 audit: re-enumerations of the groups (attack (a): independence of the order of `GroupEnum.els`) `reorderEnum E σ h` is the enumeration whose `… |
| `BC/AuditC8Main.lean` | 61 | Task C8 driver (untrusted, only prints). `lake env lean --run SNFCert/BC/AuditC8Main.lean GROUP n MODE` GROUP ∈ S3 C3 C4 D5 S4 C2xS3 and the re-orderi… |
| `BC/BC2A5.lean` | 88 | `BC₂(A₅) ≅ (ℤ/2)³`, from the definition (task R9) Same pipeline as `BC2S4.lean` (task C7), with the FAST staging of `SNFCert/BC/Fast.lean` and `StageG… |
| `BC/BC2C2S3.lean` | 105 | `BC₂(C₂ × S₃) ≃ (ℤ/2)⁵ × ℤ/4`, from the definition (task C7) Pipeline (see `docs/reports/C7_bc_step_e.md`): 1. `SNFCert/BC/Stage/C2xS3.lean` (generate… |
| `BC/BC2S3.lean` | 67 | `BC₂(S₃) ≃ ℤ/2`, from the definition (task C2, Step D) Pipeline: `s3E : GroupEnum (Equiv.Perm (Fin 3))` → *Lean* computes `relationRows` (the relation… |
| `BC/BC2S4.lean` | 91 | `BC₂(S₄) ≃ (ℤ/2)³`, from the definition (task C7) Pipeline (see `docs/reports/C7_bc_step_e.md`): 1. `SNFCert/BC/Stage/S4.lean` (generated literals + k… |
| `BC/Char.lean` | 101 | Characters of abelian subgroups (task C2, Step B, part 2) Decision D1/D3 of the spec: with `D` the exponent of `G`, a **character** of an abelian `H ≤… |
| `BC/Clean.lean` | 50 | `BCModel` with the raw relations (task C9, T1) `relationRows` is `dropTrivialRows` applied to the *raw* list of relations `syms.flatMap (relC ++ relV … |
| `BC/Declarative.lean` | 380 | Declarative description of the relations of `BC_n(G)` (task C9, T2) `relationRows` produces the relations of `BC_n(G)` with loops, `flatMap`, `if`, no… |
| `BC/Dump.lean` | 30 | Command line dump: `lake env lean --run SNFCert/BC/Dump.lean S3 2 [symbols\|matrix]`. |
| `BC/Export.lean` | 45 | Text export of the model (task C2, Steps C and D) * `symbolLines` prints the symbols in the oracle format of `docs/spec/bc_definition.md` §3 (`H=<perm… |
| `BC/Fast.lean` | 407 | Fast kernel implementations of the bottlenecks of the model (task R9) **Nothing in `Group.lean`, `Char.lean`, `Model.lean`, `Stage.lean` is changed.**… |
| `BC/Group.lean` | 197 | The computational model of a finite group (task C2, Step B, part 1) Everything that the kernel has to evaluate lives on **indices** `0, …, \|G\|-1` (n… |
| `BC/GroupA5.lean` | 91 | The 60 elements of `A₅ = alternatingGroup (Fin 5)` (task R9), each written as a product of cycles (`List.formPerm`). Membership in `alternatingGroup`,… |
| `BC/Groups.lean` | 57 | Concrete groups for the model (task C2) Each group is a Mathlib group together with a `GroupEnum` (complete, duplicate-free list; both proved by `deci… |
| `BC/GroupsS4C2S3.lean` | 95 | Complete element lists of `S₄` and `C₂ × S₃` (task C2). Completeness and the absence of duplicates are proved by `decide +kernel`; the labels are used… |
| `BC/Model.lean` | 152 | `BC_n(G)` from the direct definition (task C2, Step B, part 3) Mathematics: Tschinkel–Yang–Zhang arXiv:2112.12801 §4 (after Kresch–Tschinkel Def. 8.1)… |
| `BC/RowAgree.lean` | 58 | A cheap kernel check that two lists of sparse rows give the same relation matrix (task C7) `denseRows n rows = denseRows n rows'` evaluates `n` coeffi… |
| `BC/SideCondition.lean` | 516 | The (B2) side condition, in general (task C9, T3) The code of `relB2` decides "some `b_k ∈ ⟨δ⟩`" with `charSpan D H [δ]` (fuel `\|H\|`); the paper/spe… |
| `BC/Stage.lean` | 168 | Staging lemmas for the kernel evaluation of the model (task C7) The model `GTab.relationRows` is an ordinary computation; for `S₄` one kernel evaluati… |
| `BC/Stage/C2xS3.lean` | 2326 | Staged evaluation of the model of `BC_2(C2xS3)` (task C7). Every `def` below is an UNTRUSTED literal; every `theorem ..._eq` states `computation = lit… |
| `BC/Stage/S4.lean` | 18 | Staged evaluation of the model of `BC_2(S4)` (task C7; part Glue of the split of Task R1). Every `def` is an UNTRUSTED literal; every `theorem ..._eq`… |
| `BC/StageGen.lean` | 233 | Generator of the staged literals (task C7) — UNTRUSTED `lake env lean --run SNFCert/BC/StageGen.lean GROUP n` prints a Lean module `SNFCert/BC/Stage/<… |
| `BC/StageGenF.lean` | 348 | Generator of the FAST staged literals (task R9) — UNTRUSTED `lake env lean --run SNFCert/BC/StageGenF.lean GROUP n DIR [old]` writes the staged evalua… |
| `BC/SymbolFacts.lean` | 497 | Subgroups and symbols of the model are well-behaved; the (B2) side condition for symbols (task C9, T3) For the multiplication table `E.tab` of a `Grou… |
| `BC/Tests.lean` | 69 | Kernel-checked sanity tests of the model (task C2, Step C) These are tests, not part of the definition: they check that the computed objects have the … |
| `Cert/Cmd.lean` | 499 | `#snf_cert "cert.txt" as myThm` (Task L1) ```lean #snf_cert "certs/c2s3_certificate.txt" as C2S3_group #snf_cert "certs/snf_certificates.txt" block "S… |
| `Cert/GroupFile.lean` | 173 | `GROUP 1`: pure parser for group files (Task F4) **UNTRUSTED glue**, like `Parse.lean`: the output is only used to *build terms* (a `FinGroupTable` li… |
| `Cert/Lemmas.lean` | 64 | Statements that `#snf_cert` instantiates (Task L1) The command `#snf_cert` (`SNFCert/Cert/Cmd.lean`) never writes a proof script: it builds the *argum… |
| `Cert/Parse.lean` | 302 | `cert v0`: pure parser for the plain-text SNF certificate files (`certs/*.txt`) **Everything in this file is UNTRUSTED glue** (it runs at elaboration … |
| `Cert/Target.lean` | 137 | Statements that `#snf_cert … target <term>` and `#snf_cert … strict` instantiate (Task L6) `#snf_cert "file" … as name` proves a statement about **the… |
| `Cert/TestEdge.lean` | 154 | Format edge cases for `#snf_cert` (Task A5) Files `SNFCert/Cert/testdata/edge_*.txt` are generated by `scripts/cert_make_edge.py`. Every behaviour bel… |
| `Cert/TestNegative.lean` | 294 | Negative tests for `#snf_cert` (Task L1) Every file in `SNFCert/Cert/testdata/` is the S₃ certificate (`s3.txt`) with *one* thing wrong, generated by … |
| `Cert/TestS5.lean` | 19 | `#snf_cert` on S₅ (142 × 68), sparse design (Task L1). `certs/s5_n2.txt`; group `(ℤ/2)⁶ × ℤ/4`. |
| `Cert/TestS6.lean` | 23 | `#snf_cert` on S₆ (591 × 259), sparse design (Task L1). `certs/s6_n2.txt`; group `(ℤ/2)³¹ × (ℤ/4)³ × ℤ/8`. Reads the 2.2 MB text file; ≈ 30 s and 2 GB… |
| `Cert/TestSmall.lean` | 60 | Positive tests of `#snf_cert`: S₃, S₄, C₂×S₃ (Task L1) The certificates are read from the *text files* of `certs/` (`snf_certificates.txt` contains th… |
| `Cert/TestTarget.lean` | 266 | Tests of `#snf_cert … target <term>` and `#snf_cert … strict` (Task L6) `#snf_cert "file" … as name` proves a statement about the matrix *read from th… |
| `Checker.lean` | 97 | The certificate checker * `toMat` turns exported `List (List ℤ)` data into a `Matrix`; its spec is `toMat_apply` (entry `(i,j)` is `L[i][j]`). This gl… |
| `Core.lean` | 164 | Smith normal form certificates: the group presented by an integer matrix * `A : Matrix (Fin m) (Fin n) ℤ`; the **rows** of `A` are the relations among… |
| `Data/BCModelS3.lean` | 153 | Generated certificate data (`List (List Int)` literals); no lemmas. |
| `Data/C2S3.lean` | 347 | Generated certificate data (`List (List Int)` literals); no lemmas. |
| `Data/Snf.lean` | 381 | Generated certificate data (`List (List Int)` literals); no lemmas. |
| `Instances.lean` | 208 | The real certificates for BC₂(S₃) and BC₂(S₄) Data: `SNFCert/Data/Snf.lean`, generated by `scripts/export_snf.py` from `~/Groups/bc/snf_certificates.t… |
| `InstancesC2S3.lean` | 125 | The certificate for BC₂(C₂ × S₃) New certificate, generated for this project (not from `~/Groups/bc/snf_certificates.txt`) by `scripts/gen_c2s3_cert.j… |
| `Lib/BCAuto.lean` | 335 | `#bc_auto group "g.txt" n 2 [via julia\|python] [check] as T` (Task F4, oracle mode) ```lean #bc_auto group "tests/golden/S3.group" n 2 as BC2_S3 -- c… |
| `Lib/BCCert.lean` | 299 | `#bc_cert group "g.txt" n 2 cert "c.txt" as T` (Task F4) The user supplies **a group** (`GROUP 1` file, `docs/spec/formats.md`) and **a certificate** … |
| `Lib/BCGeneric.lean` | 224 | Library spike S4 (task L4): the generic theorem `bc_of_check` Until now every group needed a hand-written file (`SNFCert/BC/BC2S3.lean`): data `denseR… |
| `Lib/Examples.lean` | 118 | Library spike S4 (task L4): examples of the generic theorem Every theorem below is obtained from `SNFCert.Lib.bc_*_of_data` (`BCGeneric.lean`) with **… |
| `Lib/GroupTab.lean` | 333 | Library spike S3 (task L3): finite groups given by a Cayley table A library user should be able to hand over **a multiplication table** instead of wri… |
| `Lib/GroupTabTests.lean` | 98 | Tests of `FinGroupTable.IsGroupTab` (library spike S3, task L3) * positive: the Cayley tables of `S₃` (6) and `S₄` (24) are accepted by `decide +kerne… |
| `Lib/TestBCAutoCache.lean` | 200 | Tests of the cache protocol and the time-out of `#bc_auto` (Task A2) Fake producers: `tests/golden/fake_oracle/` (`fake.py`; modes `zero`, `badD`, `sl… |
| `Lib/TestBCCmd.lean` | 197 | Tests of `#bc_cert` and `#bc_auto` (Task F4) Golden files: `tests/golden/` (groups `S3 C3`, certificates `S3.cert C3.cert` produced by `scripts/julia/… |
| `Modular/Action.lean` | 95 | Certificate A (soundness): a matrix identity `R * P = X * R` gives a well-defined action on `Coker R` Conventions (as in `SNFCert.Core`): the **rows**… |
| `Modular/All.lean` | 15 | Task R6 (modular-representation certificates): aggregator. See `docs/reports/R6_modular_certificates.md`; R8 additions: `docs/reports/R8_modular_next.… |
| `Modular/Audit.lean` | 19 | Axiom audit for task R6 (must list only `propext`, `Classical.choice`, `Quot.sound`). |
| `Modular/AuditR8.lean` | 23 | Axiom audit for task R8 (must list only `propext`, `Classical.choice`, `Quot.sound`). |
| `Modular/Chain.lean` | 108 | Certificate B (soundness): invariant subspaces / submodule chains over a field Column-vector convention. A representation of a group is given on gener… |
| `Modular/Norton.lean` | 128 | Tier 3: Norton's irreducibility criterion, over an arbitrary field Let `V` be a finite-dimensional vector space over a field `K`, `ρ i : V →ₗ[K] V` a … |
| `Modular/NortonChain.lean` | 160 | From irreducible diagonal blocks to maximal steps of the chain (task R8, item 1, bridge) `NortonMat.lean` proves "the block matrices `D_k` (diagonal b… |
| `Modular/NortonMat.lean` | 303 | Norton's criterion on explicit matrices (task R8, item 1: closes trusted item T5 of R6) `Norton.lean` proves Norton's criterion abstractly (linear map… |
| `Modular/Perm.lean` | 64 | Permutation matrices: cheap Certificate A The action of `GL_r(𝔽_p)` on the symbols is by permutations `σ` (`e_β ↦ e_{σ β}`). With `permMat σ r c = if … |
| `Modular/Reduction.lean` | 94 | Reduction certificate (soundness): `M ⊗ 𝔽_ℓ` as an explicit `d`-dimensional space Let `R : Matrix (Fin m) (Fin n) ℤ` be the relation matrix (`M = Coke… |
| `NegativeTests.lean` | 319 | Negative tests (task C5): the checker REJECTS corrupted certificates A checker that never says `false` would also pass every positive test. This file … |
| `NegativeTestsC10.lean` | 154 | Negative tests for the code merged on 2026-11-04/05 (task C10) The same idea as `NegativeTests.lean` (task C5): a checker that never says `false` woul… |
| `Presentation.lean` | 104 | Presented abelian groups with sparse relations (task C2, Step A) A presented abelian group has `n` generators and a *list* of relations, each relation… |
| `PresentedLattice.lean` | 215 | The relation lattice of a list of sparse rows (task C9, T1) `relMatrix m n rows` depends on the number `m` of rows and on their order. The group it pr… |
| `Roadmap/BridgeGeneral.lean` | 153 | B6c, part 3 — the general bridge `BC_n(G)` (paper, R7) `≃` `BCModel n E` (executable model), for every enumerated finite group **Chain, every link a t… |
| `Roadmap/BridgeS3.lean` | 776 | B2 — the S₃ bridge: abstract `BC₂(S₃)` (paper definition, R7) versus the executable model `BCModel 2 s3E` Part 1 (this part): the dictionary. The 11 c… |
| `Roadmap/CharBridge.lean` | 1079 | B3 — the character bridge: model characters (`ℤ/D`-valued lists) ↔ homomorphisms `H → Circle` The executable model (`SNFCert/BC/Char.lean`) stores a c… |
| `Roadmap/LemmaB.lean` | 95 | R7 — Lemma B (roadmap item **L6**) For characters `b, δ` of a finite group `H`: `b` vanishes on `ker δ` iff `b ∈ ⟨δ⟩` (a power of `δ`). This is the st… |
| `Roadmap/Mobius.lean` | 254 | Möbius inversion on finite posets, in the form used by Tschinkel–Yang–Zhang (task R4, step 4) Paper: arXiv:2112.12801 §2 (Möbius inversion) and its us… |
| `Roadmap/Pontryagin.lean` | 302 | B1 — Pontryagin duality for `Sym.gen`: "common kernel trivial" ⇔ "β generates `H^∨`" R7's `Sym` (in `Thm52Sym.lean`) formalises the paper's condition … |
| `Roadmap/PresentedIso.lean` | 70 | Isomorphism of two presented groups from an explicit integer certificate (task R4, step 5) `A₁ : m × n`, `A₂ : m' × n'` are integer matrices; the **ro… |
| `Roadmap/PsiS3.lean` | 75 | `Ψ` for `S₃`, `n = 2`: an explicit isomorphism between Julia's Theorem 5.2 group and `BCModel 2 s3E` (task R4, step 5) * `A1 := toMat 26 11 Data.BCMod… |
| `Roadmap/PsiS3Data.lean` | 94 | Certificate data for the explicit isomorphism between the group presented by the model matrix of `BCModel 2 s3E` (26 x 11) and Julia's Theorem 5.2 mat… |
| `Roadmap/RelBridge.lean` | 190 | B6b-1, part 1 — column indexing: `FreeSym G n ≃ₗ[ℤ] (Fin #symbols → ℤ)`, and sparse rows as vectors The model `BCModel n E` is `ℤ^{#symbols}` modulo t… |
| `Roadmap/RelBridgeAssembly.lean` | 215 | B6c, part 2 — assembly: the abstract relation lattice `relBC true` is the row lattice of the model For every finite group `G` given by `E : GroupEnum … |
| `Roadmap/RelBridgeB2.lean` | 231 | B6b-1, part 3 — characters: `cneg`, `csub`; the abstract symbols of (4.1)/(4.2) (Model-level relation (B2) is in `RelBridgeB2b.lean`.) * **Character a… |
| `Roadmap/RelBridgeB2b.lean` | 449 | B6b-1, part 4 — relation (B2) of the model (without the `Θ₂` term) against `B2Ctx` / `Rel.eq` of R7 Model side (`SNFCert/BC/Model.lean`, `GTab.relB2`)… |
| `Roadmap/RelBridgeBase.lean` | 199 | B6b-2, part 0 — tools shared by the (C) and `Θ₂` bridges Two generic tools, both for an *arbitrary* enumerated finite group `E : GroupEnum G`: * `tran… |
| `Roadmap/RelBridgeC.lean` | 186 | B6b-2, part 1 — relation (C): the model's conjugation rows are R7's conjugation relations The model (`SNFCert/BC/Model.lean`, `GTab.relC`) has, for a … |
| `Roadmap/RelBridgeOrd.lean` | 221 | B6c, part 1 — the pieces the assembly needs on top of B6b 1. `rowVec_append`, `rowVec_neg_single`: sparse rows as vectors, for the `Θ₂` row `base ++ [… |
| `Roadmap/RelBridgeTheta.lean` | 339 | B6b-2, part 2 — the `Θ₂` term of relation (B2): kernel, restriction, side condition The model (`SNFCert/BC/Model.lean`, `GTab.relB2`) adds to a (B2) r… |
| `Roadmap/RelBridgeV.lean` | 274 | B6b-1, part 2 — list lemmas (`setAt`, `eraseAt`, positions in a multiset list) and relation (V) * **List lemmas** (`perm_eraseAt`, `setAt_perm`, `two_… |
| `Roadmap/SubgroupBridge.lean` | 827 | B4 — completeness of the subgroup enumeration `T.subgroups` `GTab.subgroups` (`SNFCert/BC/Group.lean`) is documented as listing *all* subgroups of `G`… |
| `Roadmap/SymBridge.lean` | 577 | B6a — the symbols of the model are the symbols of the paper (R7), for an arbitrary enumerated group (part 1) Goal of B6a (see `SymBridge2.lean` for th… |
| `Roadmap/SymBridge2.lean` | 307 | B6a, part 2 — the dictionary `symOfModel` and the bijection `symbolsEquiv` For an arbitrary enumerated finite group `E : GroupEnum G` and any `n`, the… |
| `Roadmap/SymBridgeS3.lean` | 84 | B6a, part 3 — sanity checks of the general bijection on `S₃` and `C₃` * `s3_symbols_length`, `c3_symbols_length` : kernel-checked sizes of the model's… |
| `Roadmap/Thm52Conj.lean` | 250 | R7 — Theorem 5.2, part 3: the conjugation relation (C), and the full `BC_n(G) ≃ BC′_n(G)` (C): `(H, Y, β) = (gHg⁻¹, gYg⁻¹, β^g)` for all `g ∈ G`, with… |
| `Roadmap/Thm52Cross.lean` | 65 | Cross-corollary (task R4, step 1): Julia's Theorem-5.2 matrix and the direct definition give isomorphic groups For `G ∈ {S₃, S₄, C₂×S₃}` the repositor… |
| `Roadmap/Thm52Decomp.lean` | 209 | R7 — decomposition (5.2): `BC′_n(G) ≃ ⨁_{[H,Y]} (symbols of the class [H,Y]) / (relations of the class)` (roadmap **L10**) * `quotient_decomp` (generi… |
| `Roadmap/Thm52Example.lean` | 54 | R7 — non-vacuity check: an explicit symbol of `SC₁(C₂)` `G = C₂ = Multiplicative (ZMod 2)`, `H = Y = G`, `β = {χ}` with `χ` the sign character. This s… |
| `Roadmap/Thm52Rel.lean` | 398 | R7 — Theorem 5.2, part 2: the relations (V), (4.1), (4.2)/(B2′), compatibility of `Ψ`, `Φ`, and `BC ≃ BC′` (roadmap items **L5, L7, L8, L9**, *without… |
| `Roadmap/Thm52S3.lean` | 172 | R7 — sanity checks of the abstract development on `S₃` (and a non-vacuity check) * If every symbol's group `H` has no subgroup other than `1` and `H` … |
| `Roadmap/Thm52Sym.lean` | 301 | R7 — Theorem 5.2 (Tschinkel–Yang–Zhang), part 1: symbols, `Ψ`, `Φ`, and `Ψ ∘ Φ = Φ ∘ Ψ = id` This is roadmap items **L3** and **L4** of `docs/reports/… |
| `Sparse/Bridge.lean` | 60 | From a sparse certificate to the dense `Certificate` (Task R1) The legacy instances (`SNFCert/Instances.lean`, `SNFCert/InstancesC2S3.lean`) state the… |
| `Sparse/Defs.lean` | 137 | Sparse integer matrices as row lists (Task C1): definitions A sparse matrix is a `List` of rows; a row is a `List (ℕ × ℤ)` of `(column, value)` pairs.… |
| `Sparse/Soundness.lean` | 406 | Sparse integer matrices as row lists (Task C1): soundness * `toMat_mulS`: `toMat m n (mulS X Y) = toMat m k X * toMat k n Y` when the columns of `X` a… |
| `SparseInstances.lean` | 245 | Sparse certificates: S₃, S₄, C₂×S₃, A₅, D₅, D₇, S₅, S₆ (Task C1) Data: `SNFCert/Data/Sparse/*.lean`, generated by `scripts/export_snf_sparse.py` from … |
| `SparseSmall.lean` | 117 | Sparse certificates: S₃, S₄, C₂×S₃ (Task C1; split out of `SparseInstances.lean` in Task R1) The three smallest certificates, in their own module so t… |
| `Spike/Checks.lean` | 20 | Phase 0 spike: the real S_3 and S_4 certificates, checked by the Lean kernel. Trust: the kernel only (`decide +kernel` adds no axioms). Unimodularity … |
| `Spike/Lists.lean` | 21 | Spike: list-based executable checker (no Mathlib matrices). |
| `Torsion.lean` | 163 | Theorem 2: splitting `Π_j ℤ/\|d_j\|` into a free part and a torsion part Index bookkeeping only (no new mathematics): drop the `ℤ/1` factors, split of… |
| `Toy.lean` | 95 | Phase 0 toy: a 2x2 cokernel isomorphism `A = [[2,4],[6,8]]`, `U A V = D = diag(2,4)`, with explicit unimodular `U`, `V`. The group is `Z^2 / rowspan(A… |

### Grupos de archivos generados o repetitivos (un renglón por grupo)

| grupo | archivos | líneas |
|---|---:|---:|
| BC/Stage/S4Parts/* (generado, C7/R1) | 6 | 7838 |
| BC/StageF/A5/* (generado, R9) | 26 | 20341 |
| BC/StageF/C2xS3/* (generado, R9) | 17 | 2509 |
| BC/StageF/S4/* (generado, R9) | 21 | 7022 |
| Data/Sparse/* (generado) | 11 | 20576 |
| Lib/Data/* (generado) | 1 | 53 |
| Modular/Data/* (generado) | 5 | 758 |
| Spike/Experiments/* (experimentos de la fase 0) | 12 | 50 |

## 5. Carpetas que no son Lean (MEDIDO: conteos de `git ls-files`)
| carpeta | contenido | notas |
|---|---|---|
| raíz | `README.md`, `CLAUDE.md`, `AGENTS.md` (reglas para agentes), `TRUST.md` (qué garantiza cada comando y qué no), `NOTES.md` (bitácora de lo escrito con IA), `LICENSE` (MIT), `lakefile.toml`, `lean-toolchain` (`v4.35.0`), `lake-manifest.json` | `TRUST.md` es el documento a leer antes de confiar en cualquier teorema |
| `certs/` (17) | certificados de texto producidos por Julia (S₃…S₆, D₅, D₇, A₅, C₂×S₃, matrices del modelo) y `oracle/` (símbolos de la definición directa) | entrada no confiable; Lean los vuelve a verificar |
| `scripts/` (111) | `ci.sh` (los gates), `check_layers.py`, `axioms_gate.py`, exportadores `export_snf*.py`, generadores de etapas `regen_*`, `gen_*`, `julia/snf_oracle.jl`, `modcert/`, `timeit.py` | los generadores de Julia necesitan Julia+OSCAR (solo en tu Mac) |
| `tests/` (33) | `golden/` (grupos y certificados para `#bc_cert`/`#bc_auto`, productores falsos para pruebas de caché y *timeout*) y `lean/A6TargetAxiom.lean`, `lean/A3KernelOff.lean` | usados por los gates del CI |
| `experiments/` (≈ 210) | `R5/`, `hexprobe/` (comparación con la biblioteca Smith de Lean FRO), `L5/`, `L2/`, `downstream/` (proyecto Lake externo que usa la biblioteca), `R8/`, `R1/`, `R4/` | exploración y evidencia; no es parte de la biblioteca |
| `docs/` (≈ 182) | `design/` (plan, `decisions.md`, `library.md`, `next_steps.md`), `spec/` (`bc_definition.md`, `formats.md`), `reports/` (40 informes `.md` de tareas y auditorías (más carpetas de datos), incl. dos de GPT/Codex), `guide/` (guías: `lean/`, `pipeline/`, `library/`, `research/`), `paper_notes/` (notas en español sobre el artículo), `patches/julia/` | lectura para ti y para la defensa |
| `tasks/` (15) | encargos de las tareas C/R iniciales | histórico |
| `paper/` | `writeup.tex` + `Makefile` | borrador al día con el puente general (PR #40); sin compilar, demasiado largo (ver §2) |
| `data/` | `bc_table.csv`, `group_invariants.csv`, `modcert/`, `crossmore/` | tablas de resultados |
| `demo/` (7) | kit de la demo en vivo del progress check (D3): `README.md` (guion de 5 min, en español), `Demo1…Demo5_*.lean`, `run_all.sh` | se ejecuta con `bash demo/run_all.sh`; no es parte de Lake; los `.lean` entran en el gate de palabras prohibidas |
| `ci/` | `github-actions-ci.yml` (plantilla), `AxiomsExtra.lean` | GitHub no ejecuta CI en este repo; el gate real es `scripts/ci.sh` |
| `docbuild/` | `lakefile.toml` para construir documentación | no probado en esta sesión |

## 6. Cómo se comprueba
Medición histórica: 9 gates pasaron en `46d5d37`. Estado actual (lectura de `scripts/ci.sh`, sin ejecutarlo en esta revisión):
14 gates: `lake build` · `forbidden tokens` · `axioms gate` · `python suites` · `layer check` ·
`review packet coverage` · `third oracle (direct definition, Python)` · `data-file deps (static)` ·
`bc_auto producer/cache tests` · `target-axiom test` · `kernel-off test` · `downstream project` ·
`downstream gate negative test` · `lake data-file rebuild test`.
El tercer oráculo, `scripts/bc_direct_indep.py`, aporta evidencia independiente (23/23 valores hasta A₆ según STATUS; 11 casos en CI), no prueba.

## 7. Qué leer primero
`docs/STATUS.md` → `README.md` → `TRUST.md` → `docs/guide/research/results_table.md` → `docs/reports/B6c_assembly.md` (cadena completa del puente) → `docs/design/next_steps.md` (plan, puesto al día el 6 nov) y `docs/guide/research/review_packet.md` (tu guía de revisión de los `REVIEW:`).
