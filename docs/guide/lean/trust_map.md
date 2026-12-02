# Mapa de confianza — ¿qué se confía exactamente para cada teorema principal?

> **Estado (2 dic 2026): documento histórico.** Los punteros `archivo:línea` de este mapa vienen de la rama citada y **no se re-comprobaron**; el mapa de confianza vigente es [`TRUST.md`](../../../TRUST.md) y la hoja canónica es [`docs/STATUS.md`](../../STATUS.md). No recoge el Lema 5.1 (22 nov).
> Guía en español. Todo lo marcado con `archivo:línea` fue leído en el código de la rama `claude/fervent-edison-6xfg1x` (sobre `master` = `8321a1f`).
> Las afirmaciones sobre axiomas de módulos que **no** compilé yo se atribuyen a su fuente y se marcan así. Mapa general: [README.md](README.md).
> Para la parte de Julia/Python/exportadores, ver también la guía del pipeline (`docs/guide/pipeline/`, escrita por otra sesión; **no verificada aquí**).

## 0. Las capas de confianza (de más a menos fundamental)

| id | qué se confía | por qué hay que confiarlo | cómo se podría reducir |
|---|---|---|---|
| **K** | el **núcleo (kernel) de Lean 4.35.0**, incluida la aritmética de `Nat`/`Int` acelerada y la reducción de `decide +kernel` | es la base de cualquier prueba en Lean; `decide +kernel` **no añade axiomas** (a diferencia de `native_decide`, que añade `Lean.ofReduceBool` y confía en el compilador) | irreducible (se puede reverificar con un verificador externo, no hecho aquí) |
| **A** | los 3 axiomas estándar `propext`, `Classical.choice`, `Quot.sound` | los de Mathlib | – |
| **M** | **Mathlib** (tag `v4.35.0`): que `Matrix`, `Submodule`, `⧸`, `ZMod`, `Equiv.Perm`, `DihedralGroup`, `Multiplicative`, `IncidenceAlgebra.mu` signifiquen lo que se cree | las definiciones de Mathlib no se reprueban | revisar los pocos que se usan |
| **S** | **los enunciados** (statements): `rowSpan`, `Coker`, `IsDiagRect`, `diagEntry`, `freeRank`, `torsionInvariants`, `Certificate.check`, `toMat`, `SparseMat.toMat`, `SparseCertificate`, y los enunciados de los teoremas | Lean no puede comprobar que un enunciado "diga lo que quieres"; **son tuyos** (CLAUDE.md) | revisión humana (`REVIEW:`) |
| **D** | **el modelo ejecutable y la definición abstracta** (`BC/Group.lean`, `BC/Char.lean`, `BC/Model.lean`, `Roadmap/Thm52Sym.lean`, `Roadmap/Thm52Rel.lean`, `Roadmap/Thm52Conj.lean`: los `REVIEW:`) — solo para `BC2_*` y lo que depende de ellas | es la formalización de la definición del paper §4; ninguna herramienta compara con el paper | revisión humana contra el paper; auditorías C8/C9 reducen riesgo pero no lo eliminan |
| **J** | **Julia/OSCAR** y que la matriz `Data.*.A` de Teorema 5.2 sea la de `BC_n(G)` | solo para los teoremas `S*_group`, `*_sparse_group` sobre matrices de Julia | `Roadmap/Thm52Cross.lean` y `Thm52CrossMore.lean` (S₃, S₄, C₂×S₃, A₅, D₅, D₇: grupos isomorfos); falta el enlace general con los bloques |
| **E** | exportadores, generadores (`scripts/export_snf*.py`, `snf_py.py`, `StageGen.lean`, `r4_psi_s3.py`, `modcert/*`) | **NO se confía**: producen *datos*; si un dato es incorrecto, `decide +kernel` falla, no se prueba un teorema falso | – |

La frase clave del proyecto (`CLAUDE.md`): `Julia/OSCAR (no confiable) → certs/*.txt → scripts/export_snf*.py (no confiable) → SNFCert/Data/*.lean → kernel de Lean`.
**La brecha que Lean NO cierra** para las matrices de Julia: que `A` sea la matriz de relaciones de `BC_n(G)`. El modelo `BCModel` y el puente `bridge_general` permiten cálculos independientes y su transferencia a la definición abstracta. Convención: arXiv v1 (dic. 2021), `H ≠ 1`, `n ≥ 1`; `n = 0` y el sector trivial de 2024 quedan fuera de alcance.

---

## 1. Qué se confía para cada teorema principal

### T-A. `coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`, `Certificate.sound`, `SparseCertificate.sound`
* Se confía: **K, A, M, S** (los enunciados de `Core.lean:157`, `Torsion.lean:154`, `Checker.lean:91`, `Soundness.lean:375`).
* **No** se confía nada externo: no hay datos. Axiomas: estándar (`Axioms.lean:13-15,22`; listado de R1 `docs/reports/R1_data/axioms_after_step6.txt`, *no recompilado por mí*).
* Qué NO dicen: nada sobre `BC_n(G)`.

### T-B. `S3_group`, `S4_group`, `C2S3_group` (denso; enunciados fijados por CLAUDE.md)
`Instances.lean:183,197`, `InstancesC2S3.lean:108`.
* Se confía: **K, A, M, S** + el glue **`toMat`** (`Checker.lean:22`) + la **corrección de los enunciados** de forma (`10 7`, `54 32`, `59 42`: literales repetidos a mano, C5-F3; están ligados por `S*_wf`, `Instances.lean:24,28`, `InstancesC2S3.lean:27`).
* **Datos** `Data.S3.*`, `Data.S4.*`, `Data.C2xS3.*`: no confiables en sí (el kernel los re-verifica). Desde R1 `S*_check` se prueban *desde* los certificados dispersos + una igualdad de listas (`S3_dense_eq`, etc.).
* **J**: el enunciado es sobre `Coker (toMat … Data.X.A)`, **no** sobre `BC_n(G)`. Que `Data.X.A` sea la matriz del Teorema 5.2 viene de Julia. La coincidencia con el paper `(ℤ/2)⁵×ℤ/4` la comprueba el script de Julia (`NOTES.md`, "BC_2(C2 x S3) certificate"), no Lean.

### T-C. `X_sparse_group` para S₃, S₄, C₂×S₃, A₅, D₅, D₇, S₅, S₆ (`SparseSmall.lean`, `SparseInstances.lean`)
* Se confía: **K, A, M, S** + `SparseMat.toMat` (`Sparse/Defs.lean:42`, `REVIEW:` `:38`) + el significado de `diagS`/`idS` (C1 §5.3).
* `SparseMat.WF` **no** se usa más allá de `WF_col_lt` (C1 §5.4).
* **J**: igual que T-B. A₅, D₅ y D₇ ya se comparan con `BCModel` mediante `thm52_A5_iso_BCModel`, `thm52_D5_iso_BCModel`, `thm52_D7_iso_BCModel` (`SNFCert/Thm52CrossMore.lean`); D₅/D₇ usan tablas leídas de `data/crossmore/`. Para S₅ y S₆ solo hay certificados de la matriz de Julia.

### T-D. `BC2_S3`, `BC2_C2S3`, `BC2_S4`, `BC2_A5` (`BC/BC2S3.lean`, `BC/BC2C2S3.lean`, `BC/BC2S4.lean`, `BC/BC2A5.lean`)
* Se confía: **K, A, M, S** y **D** (todos los `REVIEW:` de `Group.lean`, `Char.lean`, `Model.lean`; `BCModel` en `Model.lean:148`).
* **Entra el grupo de Mathlib solo por `GroupEnum`** (`Group.lean:63`): una lista completa sin repetidos (la completitud/no-repetición de `s3els`, `s4els`, `c2s3els` se prueba por `decide +kernel`, `Groups.lean:24-25`, `GroupsS4C2S3.lean:39-40,61-62`); `GroupEnum.tab_spec` (`Group.lean:185`) **prueba** que la tabla extraída es la multiplicación de `G`. Confías en que `Perm (Fin 3)`, `Perm (Fin 4)`, `Multiplicative (ZMod 2) × Perm (Fin 3)` de Mathlib sean esos grupos.
* **Datos y generadores no confiables (E):** `Data/BCModelS3.lean`, `Data/Sparse/BCModel*.lean`, `Stage/*` (literales) y `StageGen.lean`. El kernel verifica `computation = literal` (`rows_eq`, `symbols_eq`) y `rowsAgree`; el certificado `U A V = D` lo verifica `SparseCertificate.check`. Por tanto el exportador **no** es parte de la base de confianza de estos cuatro teoremas; A₅ usa `BC/StageF/A5/`.
* **Límites de C9 y su estado actual** (C9 §"Honest list", C2 §deviations):
  1. ~~**completitud** de `T.subgroups` y de `T.chars`~~ — `subgroups_spec`/`symbol_spec` (en `SymbolFacts.lean`) solo prueban que lo hallado *es* subgrupo/carácter, pero la completitud **ya está probada** en general para todo `E : GroupEnum G`: `subgroups_complete` (B4, `Roadmap/SubgroupBridge.lean`) y `toCircle_surjective`/`chars_bridge` (B3, `Roadmap/CharBridge.lean`), ensambladas en `bridge_general` (B6c, `Roadmap/BridgeGeneral.lean`). Este apartado T-D describe los teoremas `BC2_*` *por sí solos*: esos teoremas no usan la completitud; solo la usa el puente al `BC_n(G)` abstracto;
  2. la correspondencia de símbolos, incluida la generación de `H^∨`, está incorporada a `bridge_general`; sigue siendo tuya la revisión de los enunciados contra el paper;
  3. que `lexLt` sea orden total (los multiconjuntos se guardan como listas ordenadas);
  4. **independencia del orden de `els`** (T4 de C9: no intentado en `BC/`); evidencia empírica en C8 y `BC/AuditC8.lean`. Ahora hay una prueba *como isomorfismo abstracto*: `BCModel_enum_independent` (B6c, `Roadmap/BridgeGeneral.lean`), que no dice nada sobre las matrices;
  5. el **agujero `colOf`** (`Model.lean:81`): un no-símbolo se manda a la columna `#symbols` y `relMatrix` la ignora (C8-F2); en forma declarativa es la convención `genVec s = 0`; se controla con `rowsInRangeOK`/`chunks_inRange` para los grupos concretos;
  6. que la **especificación** `docs/spec/bc_definition.md` §1 sea la definición del paper (revisión humana; C8 §8 lista lo que hay que leer a mano);
  7. el término **`Θ₂`** casi no se ejercita en la tabla de la especificación (C8-F1); su signo se validó con `scripts/theta_check.jl` (C₃×C₃, C₂×C₄) — script de Julia fuera de Lean.

Los cuatro cálculos se transfieren a la definición abstracta mediante `abstract_of_model`: `BC2_S3_abstract_general` (`Roadmap/BridgeGeneral.lean`), `BC2_S4_abstract`, `BC2_C2S3_abstract`, `BC2_A5_abstract` (`SNFCert/AbstractExamples.lean`). Esto añade a la revisión humana las definiciones abstractas y el enunciado del puente.

### T-E. Equivalencias de C9: `BCModel.equivRaw`, `BCModel.equivDecl`, `BCModel.equivDeclP`, `side_condition_iff`, `mem_charSpan_iff`, `subgroups_spec`…
* Se confía: **K, A, M, S** + los `REVIEW:` de `Declarative.lean` y `SymbolFacts.lean:448-465` (que las relaciones declarativas sean las del spec).
* Efecto: quita de la base de confianza (a) la limpieza `dropTrivialRows`, (b) el código de la condición lateral de (B2). **No** quita la lista de símbolos.

### T-F. `Roadmap`: `thm52_*_iso_BCModel`, `thm52_S3_psi_iso`, `lemma_2_1`, `weisner_inf`, `mu_map`, `phi_psi`…
* `Thm52Cross`: hereda de T-C y T-D; añade solo composición de isomorfismos. **No** prueba el Teorema 5.2 ni que el isomorfismo sea el de `Ψ`.
* `PsiS3`: datos `Q R P1 P2 M N` no confiables (generados por `scripts/r4_psi_s3.py`); las 4 ecuaciones las verifica el kernel (`PsiS3.lean:44-47`). La identificación de las columnas de `A2` con símbolos se *lee*, no se prueba.
* `Mobius`: **K, A, M, S** (solo posets/retículos finitos; sin datos).
* `theorem52` (`Roadmap/Thm52Conj.lean`) prueba el **Teorema 5.2 (BC ≅ BC′)**. `BCprime_decomp` (`Roadmap/Thm52Decomp.lean`) da la forma débil de (5.2); el Lema 5.1 y la forma fuerte siguen pendientes.

### T-G. `Modular/*`
* Los teoremas de solidez de formato (`actionEquiv`, `certA_of_perm`, `reductionEquiv`, `chainSub_invariant`, `finrank_chainSub_*`, `norton`) dependen solo de **K, A, M, S**.
* Las instancias `Data/P2R2N2L2`, `P3R2N2L3` verifican por kernel ecuaciones matriciales sobre datos de `scripts/modcert/` (E). **Confianza adicional:** que `R` sea la matriz de relaciones de `B_n(𝔽_p^r)` (modelo `scripts/modcert/bn.py`, validado numéricamente contra Julia, **no probado**) y que `Norton` se aplique (el teorema no está conectado a ninguna instancia: `Norton.lean:21`).

---

## 2. Qué encontró cada auditoría/informe (resumen verificable)

| informe | qué hizo | hallazgos principales | dónde |
|---|---|---|---|
| **C1** `docs/reports/C1_fast_checker.md` | checker disperso | lista exacta de lo confiable (§5); S₄ ≈ 0,4 s, S₆ ≈ 12 s en el kernel (según NOTES) | `Sparse/*`, `SparseInstances` |
| **C5** `docs/reports/C5_audit.md` | auditoría roja del núcleo + `NegativeTests` | **sin fallo de solidez**. F1 (medio): sin enlace Lean `A ↔ BC_n(G)`; F2: fuente S₃/S₄ fuera del repo (ya resuelto: `certs/snf_certificates.txt`); F3: formas repetidas a mano; F4: pocos `example`; F5: `check` no exige la cadena de divisibilidad; F6: coste de build | `Core`…`Instances`, `NegativeTests` |
| **C2** `docs/reports/C2_bc_model.md` | definir `BC_n(G)` en Lean | modelo para `GroupEnum`; sin discrepancia con Julia; 8 desviaciones declaradas (p. ej. (C) para **todo** `g`, no solo generadores; limpieza de filas) | `BC/*` |
| **C7** `docs/reports/C7_bc_step_e.md` | `BC2_C2S3`, `BC2_S4` por etapas | pruebas `computation = literal`; ningún `REVIEW:` cambiado | `BC/Stage*` |
| **C8** `docs/reports/C8_bc_audit.md` | auditoría con 3ª implementación (Python) | símbolos y retículos de filas (Hermite) iguales en 19 configuraciones; F1 `Θ₂` poco ejercitado, F2 `colOf`, F3 (V) por posiciones, F4 docstring, F6 torsión de `BC₂(C_p)` | `BC/AuditC8`, `scripts/audit_bc_py.py` |
| **C9** `docs/reports/C9_bc_foundations.md` | fundamentos | T1, T2, T3 hechos; T4 (orden de `els`) no intentado; lista de lo que sigue confiable | `PresentedLattice`, `BC/Clean`, `Declarative`, `SideCondition`, `SymbolFacts` |
| **R1** `docs/reports/R1_lean_perf.md` | rendimiento | `S*_check` ahora desde lo disperso (115/177 s → ~20 s); S₄ stage 247 → 136 s; build limpio 235 s dentro de un cgroup de 8 GB; **enunciados y axiomas sin cambios** | `Sparse/Bridge`, `SparseSmall`, `BC/Stage/S4Parts` |
| **R4** `docs/reports/R4_formal_roadmap.md` | hoja de ruta Teorema 5.2 | lo probado: `Thm52Cross`, `PsiS3`, Möbius; 16 erratas/lagunas del paper (leído por R4); L0–L12 con L0, L1, L1′, L2 hechos | `Roadmap/*` |
| **R6** `docs/reports/R6_modular_certificates.md` | certificados modulares | solidez de formatos probada; `bn.py` validado no probado; Norton no cableado a datos | `Modular/*` |

## 3. Axiomas: lo que pude confirmar y lo que no

* **Desde el código fuente** (`SNFCert/Axioms.lean`): el archivo solo imprime axiomas; no declara ninguno. El gate de `scripts/ci.sh` distingue código, comentarios y fixtures de pruebas; los tests negativos y de comandos están en `SNFCertTests.lean`, segundo objetivo por defecto, fuera de las importaciones de `SNFCert.lean`. La auditoría actual también incluye `ci/AxiomsExtra.lean`; los resultados de R1 que siguen son históricos, no una nueva ejecución.
* **Listado de R1** (`docs/reports/R1_data/axioms_after_step6.txt`): todos los teoremas núcleo/dispersos/`BC2_*` listan `[propext, Classical.choice, Quot.sound]`; los cuatro con `[propext]` solo son `S4cert_corrupt_check`, `S6cert_corrupt_check`, `Stage.C2xS3.symbols_eq`, `Stage.S4.symbols_eq`.
* **Lo que recompilé yo** (ver "Verificación realizada" en el [README](README.md)): `#print axioms` con salida `[propext, Classical.choice, Quot.sound]` para `coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`, `Certificate.sound`, `S3_group`, `S4_group`, `C2S3_group`, `SparseCertificate.sound`, `S3/S4/C2xS3_sparse_group`, `BC2_S3`, `thm52_S3_psi_iso`, `side_condition_iff`, `mem_charSpan_iff`, `subgroups_spec`, `BCModel.equivRaw/equivDecl/equivDeclP`, `rowLattice_dropTrivialRows`, `NegativeTests.mutA_rejected`, y (de los `#print` del propio build) 7 teoremas de `Roadmap/Mobius` y los 13 de `Modular/Audit`.
* **NO VERIFICADO por mí** (no recompilé `Stage/S4*`, `BC2S4`, `BC2C2S3`, `Thm52Cross`, `SparseInstances`, `Axioms`): los axiomas de `BC2_S4`, `BC2_C2S3`, `X_sparse_group` para A₅…S₆ y `thm52_{S4,C2S3}_iso_BCModel`; se atribuyen al listado de R1 (`axioms_after_step6.txt`) y a C7.

## 4. Preguntas rápidas de confianza
* *¿Puede un `Data/*.lean` incorrecto producir un teorema falso?* No: el kernel falla (`decide +kernel` no cierra) — ver `NegativeTests` y `SparseInstances.lean:215-242`.
* *¿Puede el exportador cambiar el significado de `A`?* Para `S*_group` sí, en el sentido de que la matriz "pertenece a Julia"; para `BC2_*` no, porque Lean recalcula `A` y compara (`S3_rows_dense`, `rows_agree`).
* *¿Qué se confía de `GroupEnum`?* Que `els` sea completa y sin repetidos (en el tipo) y que Mathlib defina `Perm`, `ZMod`, etc. (M). `tab_spec` prueba que la tabla es la multiplicación.
