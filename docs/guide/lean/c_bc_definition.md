# Familia (c) — `Presentation`, `PresentedLattice` y `BC/*`: el modelo ejecutable de `BC_n(G)` en Lean

> Guía en español; código e identificadores en inglés. `archivo:línea` leído en la rama `claude/fervent-edison-6xfg1x`. Mapa general: [README.md](README.md).
> Especificación matemática que implementa esta familia: `docs/spec/bc_definition.md` §1 (relaciones (C), (V), (B2) con el término `Θ₂`).
> **Los `REVIEW:` de esta familia requieren tu lectura contra el paper.** Convención: arXiv v1 (dic. 2021), `H ≠ 1`, `n ≥ 1`; `n = 0` y el sector trivial de 2024 quedan fuera de alcance.

Cadena de ideas:
```
G : grupo de Mathlib + GroupEnum (lista completa sin repetidos)  ──►  GTab (tabla de multiplicar en ℕ)
  ──► subgroups, cent, ysOf ──► chars (H^∨ como listas de valores mod D) ──► symbols (H,Y,β)
  ──► relationRows (C),(V),(B2) ──► BCModel n E := PresentedGroup … relationRows       (Model.lean)
  ──► [C9] el mismo grupo con relaciones "declarativas" (Declarative, SymbolFacts) y sin limpieza (Clean)
  ──► [C2/C7] BC2_S3, BC2_S4, BC2_C2S3: se calcula relationRows en el kernel (por etapas) y se aplica el checker disperso
```

---

## 1. `SNFCert/Presentation.lean` (104 líneas) — grupos presentados con filas dispersas

| declaración | línea | qué es |
|---|---|---|
| `SparseRow := List (ℕ × ℤ)` | `Presentation.lean:23` | fila dispersa (**ojo**: distinta de `Sparse.SRow` de la familia (b): aquí las columnas repetidas se suman y no se exige orden) |
| `SparseRow.coeff r j` | `:26` | coeficiente de la columna `j` (suma de las entradas con esa columna) |
| `relMatrix m n rows` | `:33` | matriz `m×n` cuya fila `i` es `rows[i]` (ceros más allá de la lista) |
| **`PresentedGroup m n rows`** | `:39` | `Coker (relMatrix m n rows)` = `ℤⁿ/⟨rows⟩` |
| `SparseRow.addTerm`, `normalize` | `:42`, `:48` | fusionar columnas repetidas y quitar coeficientes `0` |
| **`dropTrivialRows`** | `:53` | normaliza, quita filas vacías y filas repetidas |
| `SparseRow.inRange`, `denseRows` | `:58`, `:61` | filas con columnas `< n`; vista densa |
| `relMatrix_eq_toMat` | `:70` | `relMatrix m n rows = toMat m n (denseRows n rows)` (puente con el exportador) |
| `PresentedGroup.equiv_of_check` | `:88` | si `c.A = relMatrix …` y `c.check`, se aplica `Certificate.sound` |
| `PresentedGroup.nonempty_equiv_congr` | `:99` | cambiar `m n` por números iguales (de `rows.length`, `#symbols` a numerales) |

Idea: `relMatrix` es el puente entre "lista de relaciones" y "matriz para el checker". Sin trucos matemáticos.
**Qué revisar:** que `relMatrix` ponga la relación `i` en la fila `i` (coherente con `Coker` = filas = relaciones).
**No creer:** que `relMatrix` conserve nada del orden — el grupo solo depende del retículo (ver §2).

## 2. `SNFCert/PresentedLattice.lean` (215 líneas) — tarea C9 T1

El grupo `PresentedGroup` depende del *retículo* generado por las filas, no de su número, orden ni repeticiones.

* `rowLattice n rows` (`PresentedLattice.lean:26`): `Submodule.span` de los vectores de coeficientes.
* **`rowSpan_relMatrix`** (`:42`): `rowSpan (relMatrix rows.length n rows) = rowLattice n rows`.
* **`SparseRow.coeff_normalize`** (`:131`): `normalize` no cambia ningún coeficiente.
* `mem_dropTrivialRows` (`:170`): `x ∈ dropTrivialRows rows ↔ ∃ r ∈ rows, x = r.normalize ∧ r.normalize ≠ []`.
* **`rowLattice_dropTrivialRows`** (`:184`): `dropTrivialRows` no cambia el retículo, **para cualquier lista de filas**.
* `PresentedGroup.equivDropTrivialRows` (`:209`): isomorfismo entre el grupo de las filas limpias y el de las crudas.

Consecuencia para ti: **la limpieza que hace `relationRows` no es parte de la definición matemática** (C2 la documentó como desviación 3; C9 lo probó).
`#print axioms` de estos teoremas en `SNFCert/Axioms.lean:45-47`: solo los tres axiomas estándar.

## 3. `SNFCert/BC/Group.lean` (197 líneas) — modelo computacional del grupo finito

Todo lo que evalúa el kernel vive sobre **índices** `0..|G|-1` y listas de índices, con recursión estructural.

| declaración | línea | `REVIEW:`? | qué es |
|---|---|---|---|
| utilidades `insertBy`, `sortBy`, `lexLt`, `dedupAdj`, `uniq`, `sortNat`, `subsetB` | `Group.lean:25-56` | no | listas y orden lexicográfico (**`lexLt` como orden total no está probado**) |
| **`structure GroupEnum G`** | `:63` | **sí** (`:59`) | `els : List G`, `nodup`, `complete`: lista completa sin repetidos |
| `structure GTab` | `:68` | – | `size`, `tab` |
| **`GroupEnum.tab`** | `:74` | **sí** (`:73`) | `tab[i][j]` = índice de `els[i] * els[j]` |
| `GTab.mul/elems/one/inv/conj/order` | `:79-100` | – | operaciones sobre índices |
| **`GTab.exponent`** | `:105` | **sí** (`:103`) | `D` = mcm de los órdenes; los caracteres toman valores en `ℤ/D` |
| `closure`, `joinStep`, `cyclicReps` | `:112`, `:129`, `:143` | – | subgrupo generado; ronda de join |
| **`GTab.subgroups`** | `:152` | **sí** (`:148`) | *todos* los subgrupos (cierre de los cíclicos bajo joins, punto fijo) |
| **`isAbelian`**, **`cent`**, **`ysOf`** | `:164`, `:168`, `:172` | **sí** | `H` abeliano; centralizador `Z_G(H)`; subgrupos `Y` con `H ≤ Y ≤ Z_G(H)` |
| `GTab.conjSub` | `:177` | – | `gHg⁻¹` ordenado |
| **`GroupEnum.tab_spec`** | `:185` | – (teorema) | `els[mul i j] = els[i] * els[j]`: la tabla ES la multiplicación de `G` |

**Idea de la prueba de `tab_spec`:** `els[i]*els[j] ∈ els` por `complete`; `List.getElem_idxOf`.
**Qué revisar:** (i) cómo `GroupEnum` introduce el grupo de Mathlib; (ii) `subgroups_spec` prueba que lo hallado es un subgrupo y `subgroups_complete` (`Roadmap/SubgroupBridge.lean`) prueba la completitud para todo `GroupEnum`.
**Independencia del orden:** `BCModel_enum_independent` (`Roadmap/BridgeGeneral.lean`) da un isomorfismo entre modelos de dos enumeraciones del mismo grupo; no afirma igualdad de matrices ni de certificados.

## 4. `SNFCert/BC/Char.lean` (101 líneas) — caracteres como listas de valores

Decisión D3 del spec: `χ : H → ℤ/D`, guardado como lista de valores (representantes en `[0,D)`) en el orden de la lista ordenada `H`.

| declaración | línea | `REVIEW:`? |
|---|---|---|
| `Chr := List ℕ` | `Char.lean:17` | – |
| **`Chr.val H χ x`** | `:23` | sí (`:22`): valor del carácter en `x`; **si `x ∉ H` devuelve `0` en silencio** (`getD`) |
| `cadd`, `cneg`, `csub`, `czero` | `:26-35` | – |
| `charSpan D H gs` | `:39` | – (código; correcto probado en `SideCondition`) |
| `greedyGens`, `valueTuples`, `extendVals` | `:51`, `:56`, `:64` | – |
| **`isHom`** | `:76` | **sí** (`:74`): `χ(ab)=χ(a)+χ(b) mod D` y valores `< D` |
| **`chars T D H`** | `:85` | **sí** (`:81`): `H^∨` = todos los homomorfismos `H → ℤ/D`, ordenados; enumerados por valores sobre un generador y *verificados* con `isHom` |
| `restrictChr`, `conjChr` | `:93`, `:96` | – |

**Qué revisar:** que `isHom` exprese realmente "homomorfismo `H → ℤ/D`". **Completitud:** `toCircle_surjective` y `chars_bridge` (`Roadmap/CharBridge.lean`) la prueban en general para el modelo. `Tests.charsCountOK` solo verifica `|H^∨| = |H|` en grupos concretos (`Tests.lean:23`).

## 5. `SNFCert/BC/Model.lean` (151 líneas) — el modelo ejecutable `BCModel`

| declaración | línea | `REVIEW:` |
|---|---|---|
| **`structure Sym`** (`H Y β`) | `Model.lean:23` | sí (`:21`): símbolo `(H,Y,β)`, `β` lista **ordenada** de caracteres (multiconjunto) |
| `msets`, `eraseAt`, `setAt` | `:30`, `:38`, `:44` | – |
| **`GTab.generates`** | `:55` | sí (`:54`): `β` genera `H^∨` (con `charSpan`) |
| **`GTab.symbolsOfH`** | `:60` | sí (`:59`) |
| **`GTab.symbols T n`** | `:76` | sí (`:68-75`, línea a línea con el spec) |
| `colOf` | `:81` | – (**agujero `colOf`**: un no-símbolo da columna `#symbols` y se ignora) |
| **`relC`** | `:89` | sí (`:85`): (C) para **todo** `g ∈ G`, decisión D2 |
| **`relV`** | `:97` | sí (`:95`): (V) |
| **`relB2`** | `:113` | sí (`:103-112`): (B2) con el término `Θ₂` |
| **`relationRows`** | `:139` | sí (`:136`): unión + `dropTrivialRows` |
| **`BCModel n E`** | `:148` | sí (`:146`): `PresentedGroup (relationRows).length (symbols).length relationRows` |

**Qué revisar tú personalmente (contra el paper, §4 y (4.1), (4.2)):** TODO lo marcado `sí`. En particular
* el orden de las posiciones `i<j` y los multiconjuntos ordenados (`β` es lista ordenada con `sortBy lexLt`);
* la fórmula de `b^g(h') = b(g⁻¹ h' g)` en `conjChr` (`Char.lean:96`) y su uso en `relC`;
* **el signo y la presencia del término `Θ₂`** en `relB2` (`Model.lean:113-135`): es la parte que *menos* ejercitan las pruebas (hallazgo C8-F1; luego `scripts/theta_check.jl` validó el signo en C₃×C₃ y C₂×C₄);
* (V) se aplica a **posiciones** `i≠j`, de modo que `(H,Y,(b,b)) = 0` si `2b = 0` (hallazgo C8-F3, fijado por el oráculo, no por el paper).

**Docstring obsoleto (hallazgo C8-F4):** `Model.lean:70` dice `H != [1]` pero el código usa `H != [T.one]` (el neutro no es el índice 1 en general). Es un comentario, no un error del código.

## 6. `SNFCert/BC/Clean.lean` (50 líneas) y `SNFCert/BC/Declarative.lean` (380 líneas) — C9 T1/T2

**Clean.** `GTab.rawRows` (`Clean.lean:21`), `relationRows_eq_dropTrivialRows` (`:27`, `rfl`), `rowLattice_relationRows` (`:31`),
**`BCModel.equivRaw`** (`:41`): `BCModel n E ≃+ PresentedGroup rawRows…` (relaciones sin limpiar).

**Declarative.** Escribe las mismas relaciones como **conjuntos con cuantificadores** en `FreeSym := Sym →₀ ℤ` (`Declarative.lean:28`):

| declaración | línea (todas `REVIEW:`) |
|---|---|
| ayudantes `Sym.conj`, `dropAt`, `diff`, `setAt`, `restrict`, `kernelOf` | `:48`, `:52`, `:55`, `:59`, `:63`, `:69` |
| `genVec`, `interp` | `:76`, `:80` (columna que nombra un símbolo; `0` para un no-símbolo) |
| `GTab.declC` | `:93` | 
| `GTab.declV` | `:98` |
| `GTab.declB2eq` | `:104` |
| `GTab.declB2a`, `declB2b` | `:111`, `:119` |
| `GTab.declRels` | `:127` |

Teoremas: `mem_relB2` (`:159`; los `if`/`range`/`getD` desaparecen), `decl_le_raw` (`:252`), `raw_le_decl` (`:313`), **`GTab.lattice_decl`** (`:363`):
`(span ℤ (T.declRels n)).map (interp …) = rowLattice … (T.relationRows n)`, y **`BCModel.equivDecl`** (`:374`): `BCModel n E ≃+ ℤ^{#symbols} ⧸ (span declRels).map interp`.
Idea: ⊆ y ⊇ de retículos, mirando fila por fila qué relación declarativa la produce.
**Docstring obsoleto:** el comentario de cabecera (`Declarative.lean:17-18`) habla de `BCModel_equiv_decl`; el nombre real es `BCModel.equivDecl`.
**No creer:** que esto pruebe que la *lista de símbolos* sea correcta — las relaciones declarativas siguen cuantificando sobre `T.symbols n` (código).

## 7. `SNFCert/BC/SideCondition.lean` (516 líneas) y `SNFCert/BC/SymbolFacts.lean` (497 líneas) — C9 T3

**Problema.** El código decide "algún `b_k ∈ ⟨δ⟩`" con `charSpan D H [δ]` (fuel `|H|`); el paper dice "`β|_{ker δ}` tiene una entrada cero".

* **`mem_charSpan_iff`** (`SideCondition.lean:436`): para tabla `T`, `D ≠ 0`, `H` sin repetidos y cerrada, y caracteres `b, δ` (`ZHom`):
  `b ∈ charSpan D H [δ] ↔ ∀ x ∈ H, δ(x)=0 → b(x)=0`.
  Ingredientes: `zmod_graph` (`:58`: un subgrupo de `ZMod D × ZMod D` cuyo primer eje determina el segundo es el grafo de la mult. por algún `m`), `go_spec` (`:244`),
  `charSpan_sound` (`:326`), `cnsmul_mem_charSpan` (`:340`), `chr_ext` (`:193`), `zc_*`.
* `GroupEnum.isGroupTab` (`SymbolFacts.lean:35`): la tabla es cerrada, asociativa, `one` es neutro.
* `closure_spec` (`:174`), `subgroups_spec` (`:321`), `symbol_spec` (`:375`), `exponent_pos` (`:399`).
* **`side_condition_iff`** (`:423`): para un símbolo `s` y posiciones `i,j`, la condición del código ⇔ la redacción del paper (`restrictChr … = czero …`).
* `declB2aP`, `declB2bP`, `declRelsP` (`:448`, `:456`, `:465`, todas `REVIEW:`), **`declRelsP_eq`** (`:470`), **`BCModel.equivDeclP`** (`:491`).

Esto sustituye las pruebas por kernel de C2/C8 (`thetaEquivOK`, `Tests.lean:28`) por una demostración para **todo** grupo dado por `GroupEnum`.
**Actualización de los límites de C9:** la completitud de subgrupos y caracteres, la generación del dual y la correspondencia de relaciones están ensambladas en `bridge_general` (`Roadmap/BridgeGeneral.lean`); `BCModel_enum_independent` prueba independencia de la enumeración como grupo. Sigue pendiente la lectura humana de las definiciones contra el artículo; no se afirma independencia de la matriz o del certificado.

## 8. Grupos concretos y utilidades de prueba

* `SNFCert/BC/Groups.lean` (57 líneas): `s3E` (`Groups.lean:28`, `Perm (Fin 3)`), `c3E`, `c4E`, `d5E` (`DihedralGroup 5`), con `*_complete` y `*_nodup` por `decide +kernel` y `permLabel`/`*Labels` (solo para imprimir símbolos).
* `SNFCert/BC/GroupsS4C2S3.lean` (95 líneas, GENERADO por `scripts/gen_group_enums.py`): `s4E` (`:42`, `Perm (Fin 4)`), `c2s3E` (`:64`, `Multiplicative (ZMod 2) × Perm (Fin 3)`), `c2s3_labels_hom` (`:93`).
* `SNFCert/BC/Export.lean` (45) y `SNFCert/BC/Dump.lean` (30): imprimen símbolos/matriz para comparar con el oráculo de Julia y con `scripts/snf_py.py`. **No confiables, no entran en ningún teorema.** `Dump.lean` NO está importado por la raíz.
* `SNFCert/BC/Tests.lean` (69): `isGroupTable`, `charsCountOK`, `thetaEquivOK`, `rowsInRangeOK` (`:16-41`) y teoremas de tamaño (`s3_symbols2 : … = 11`, `c3_symbols2 = 5`, `c4_symbols2 = 11`, `d5_symbols2 = 24`, …). Son **pruebas**, no definición.

## 9. Los teoremas del grupo, por etapas (C2 + C7)

| teorema | archivo:línea | enunciado |
|---|---|---|
| **`SNFCert.BC.BC2_S3`** | `BC/BC2S3.lean:52` | `Nonempty (BCModel 2 s3E ≃+ ZMod 2)` |
| **`SNFCert.BC.BC2_C2S3`** | `BC/BC2C2S3.lean:93` | `Nonempty (BCModel 2 c2s3E ≃+ ((Fin 5 → ZMod 2) × ZMod 4))` |
| **`SNFCert.BC.BC2_S4`** | `BC/BC2S4.lean:79` | `Nonempty (BCModel 2 s4E ≃+ (Fin 3 → ZMod 2))` |
| **`BC2_A5`** | `SNFCert/BC/BC2A5.lean` | `Nonempty (BCModel 2 a5E ≃+ (Fin 3 → ZMod 2))` |

Estos resultados están **probados desde el modelo** y **transferidos a la definición abstracta**: `BC2_S3_abstract_general` (`Roadmap/BridgeGeneral.lean`), `BC2_S4_abstract`, `BC2_C2S3_abstract`, `BC2_A5_abstract` (`SNFCert/AbstractExamples.lean`).

**`BC2_S3` (denso, C2).** `S3_shape` (`BC2S3.lean:21`: 26 filas, 11 símbolos), `S3_rows_dense` (`:24`: `denseRows 11 S3rows = Data.BCModelS3.A`, `decide +kernel` — *el dato exportado ES la matriz que calcula el modelo*),
`S3bc_check` (`:39`), `S3bc_A` (`:47`), y el teorema.

**`BC2_C2S3` y `BC2_S4` (por etapas, C7).** El modelo completo no cabe en una sola evaluación del kernel para S₄ (107 símbolos, 542 filas). Se parte en etapas
`computation(literales) = literal` (`by decide +kernel`), pegadas con lemas de `BC/Stage.lean`; **ningún lema cambia una definición del modelo**:

* `SNFCert/BC/Stage.lean` (168 líneas, escrito a mano): `GTab.ext'` (`:30`), `go_step`/`go_fix`/`subgroups_stage` (`:36-49`), `ysOfW`/`ysOf_eq` (`:62,66`, `rfl`), `symbolsOfHW`/`symbols_stage`, `flatMap_stage` (`:98`), `newOf`, `joinStep_stage` (`:123`), `dedupRun`, `dropTrivialRows_eq` (`:144`), `chunk`, `relationRows_eq` (`:157`, `rfl`), `relationRows_stage` (`:160`).
* `SNFCert/BC/StageGen.lean` (233 líneas): **generador NO confiable** (`lake env lean --run SNFCert/BC/StageGen.lean GROUP n`); escribe los literales. Si un literal es falso, el `decide +kernel` correspondiente falla.
* `SNFCert/BC/Stage/C2xS3.lean` (2326 líneas, GENERADO) y `Stage/S4.lean` + `Stage/S4Parts/{Lits,A1,A2,A3,B,C}.lean` (GENERADOS; `Lits.lean` tiene 7494 líneas): los literales y los teoremas `tab_eq`, `reps_eq`, `step1/2/3`, `symbols_eq`, `rows_eq`, `chunks_inRange`… (S₄ está partido en 6 partes + pegamento por R1 para compilar en paralelo).
* `SNFCert/BC/RowAgree.lean` (58): `SparseRow.agree` (`:23`), `rowsAgree` (`:36`), `relMatrix_eq_of_rowsAgree` (`:53`): comparar las filas del modelo con el dato ordenado del certificado sin evaluar `n` coeficientes por fila (en S₄ eso costaba 75 s y 4 GB).
* `BC2C2S3.lean` / `BC2S4.lean`: `rows_eq` (`:28`), `symbols_eq` (`:32`), `shape` (`:35`: 163×68 / 542×107), `rows_agree` (`:39`), `cert : SparseCertificate …` (`:42`), `cert_check` (`:57`), `cert_invariants` (`:60`), `relMatrix_eq` (`:66`), `groupEquiv`, y el teorema final con `PresentedGroup.nonempty_equiv_congr`.

**Idea global:** `relationRows` (función del modelo, sin tocar) = literal `rowsL` (por etapas, kernel) ⇒ `relMatrix = toMat A` (`rowsAgree`) ⇒ `SparseCertificate.check` ⇒ `Coker ≃ …`.

**Qué NO debe creer un lector.**
* "Probado desde el modelo" y "transferido a la definición abstracta" no sustituyen la revisión humana de que los `REVIEW:` correspondan al artículo. Eso lo cierras tú.
* Los literales de `Stage/*` son texto no confiable, pero cada igualdad está verificada por el kernel.
* `AuditC8.lean` (79) re-enumera los grupos con otros órdenes (`reorderEnum`, `:19`) y solo *instancia* el modelo; `AuditC8Main.lean` (61) es un driver de línea de comandos y NO está en la raíz.
* `Stage/S4.lean` tardó ≈ 136 s en pared (R1, 4 núcleos); es una medición histórica, anterior al cálculo rápido de `BC/StageF/`.

## 10. Auditorías de esta familia
* **C8** (`docs/reports/C8_bc_audit.md`): tercera implementación independiente (Python `scripts/audit_bc_py.py`): conjuntos de símbolos y retículos de filas (Hermite) **iguales** en 19 configuraciones; sin discrepancias. Hallazgos: F1 (`Θ₂` casi invisible en las pruebas), F2 (agujero `colOf`), F3 (V por posiciones), F4 (docstring), F5 (alcance: C7 después lo cerró para S₄ y C₂×S₃), F6 (torsión en `BC₂(C_p)`).
* **C9** (`docs/reports/C9_bc_foundations.md`): T1, T2, T3 hechos; T4 (independencia del orden) no intentado; lista honesta de lo que sigue confiable.
* **Lo que ninguna auditoría puede hacer:** comparar la especificación con el paper — ver `docs/reports/C8_bc_audit.md` §8, "what a reader must still check against the paper by hand".
