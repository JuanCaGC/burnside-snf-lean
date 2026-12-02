# Guía de navegación del código Lean de `SNFCert` (en español)

Estado canónico: [docs/STATUS.md](../../STATUS.md); prevalece sobre las notas históricas de esta guía.

> Para Juan Camilo, que debe entender y defender oralmente (NYU Courant, MATH-GA 2650) cada parte del código Lean.
> Identificadores, rutas y fragmentos de Lean están en inglés. Todos los `archivo:línea` se leyeron en el código de la rama
> `claude/fervent-edison-6xfg1x`, que parte de `master` = `8321a1f` ("Merge PR #10: R5"). Lo que no pude comprobar está marcado `NO VERIFICADO`.
> Parte del trabajo descrito (casi todas las pruebas) fue escrito con ayuda de IA; **los enunciados son tuyos** y cada parte asistida está registrada en `NOTES.md`.

## Contenido de esta guía

| página | de qué trata |
|---|---|
| **este README** | mapa de dependencias, tabla de todos los archivos, orden de lectura, qué verifiqué yo |
| [a_core.md](a_core.md) | (a) `Core`, `Torsion`, `Checker`: Teoremas 1, 2 y solidez |
| [b_certificates.md](b_certificates.md) | (b) `Sparse/*`, `SparseSmall`, `SparseInstances`, `Instances*`, `Data/*` |
| [c_bc_definition.md](c_bc_definition.md) | (c) `Presentation`, `PresentedLattice`, `BC/*`: la definición de `BC_n(G)` en Lean, cálculo por etapas, fundamentos C9 |
| [d_roadmap.md](d_roadmap.md) | (d) `Roadmap/*`: Möbius, corolario cruzado del Teorema 5.2, `Ψ` para S₃ |
| [e_modular.md](e_modular.md) | (e) `Modular/*`: certificados de estructura modular |
| [f_audit_tests_spikes.md](f_audit_tests_spikes.md) | (f) `Axioms`, `NegativeTests`, `Toy`, `Spike/*` |
| [trust_map.md](trust_map.md) | qué se confía exactamente para cada teorema principal y qué encontró cada auditoría |
| [defense_questions.md](defense_questions.md) | 36 preguntas de examen con respuesta corta y puntero a la declaración |

## 1. El proyecto en cinco líneas

`Julia/OSCAR (no confiable) → certs/*.txt → scripts/export_snf*.py (no confiable) → SNFCert/Data/*.lean → kernel de Lean` (`CLAUDE.md`).
Para una matriz entera `A` con `U * A * V = D` (`U`, `V` unimodulares, `D` diagonal), Lean demuestra `ℤⁿ/rowspan A ≅ ℤ^(n−r) × ⨁ ℤ/dᵢ` (Teoremas 1 y 2), tiene un comprobador
con prueba de solidez (`Certificate.check`/`sound`; versión dispersa `SparseCertificate`) y lo aplica a certificados de grupos de Burnside combinatorios
`BC_n(G)` (Tschinkel–Yang–Zhang, arXiv:2112.12801). **La brecha general que sigue abierta**: que la matriz `A` de Julia sea la de `BC_n(G)`. `BC2_S3`, `BC2_S4`, `BC2_C2S3` y `BC2_A5` están probados desde el modelo `BCModel` y transferidos a la definición abstracta mediante `bridge_general` y `abstract_of_model`.
La convención es arXiv v1 (dic. 2021), `H ≠ 1`, `n ≥ 1`; `n = 0` y el sector trivial de 2024 quedan fuera de alcance.

**Teoremas principales (cabecera):**

| teorema | archivo:línea | dice |
|---|---|---|
| `coker_equiv_pi_zmod` | `Core.lean:157` | Teorema 1 |
| `coker_equiv_free_prod_torsion` | `Torsion.lean:154` | Teorema 2 |
| `Certificate.sound` | `Checker.lean:91` | `check = true →` el grupo se lee de `D` |
| `SparseCertificate.sound` | `Sparse/Soundness.lean:375` | ídem para el checker disperso |
| `S3_group`, `S4_group`, `C2S3_group` | `Instances.lean:183,197`; `InstancesC2S3.lean:108` | `ℤ/2`, `(ℤ/2)³`, `(ℤ/2)⁵×ℤ/4` para la **matriz de Julia** |
| `X_sparse_group` (S₃…S₆, A₅, D₅, D₇) | `SparseSmall.lean`, `SparseInstances.lean` | grupos de las matrices de Julia (más grandes) |
| `BC2_S3`, `BC2_C2S3`, `BC2_S4`, `BC2_A5` | `BC/BC2S3.lean`, `BC/BC2C2S3.lean`, `BC/BC2S4.lean`, `BC/BC2A5.lean` | los grupos **probados desde el modelo** `BCModel` |
| `thm52_*_iso_BCModel`, `thm52_S3_psi_iso` | `Roadmap/Thm52Cross.lean`, `Thm52CrossMore.lean`; `Roadmap/PsiS3.lean:63` | ambas matrices dan grupos isomorfos |

Los corolarios `BC2_S3_abstract_general` (`Roadmap/BridgeGeneral.lean`), `BC2_S4_abstract`, `BC2_C2S3_abstract` y `BC2_A5_abstract` (`AbstractExamples.lean`) dan los resultados en la definición abstracta. `theorem52` prueba el Teorema 5.2 (BC ≅ BC′); el Lema 5.1 y la forma fuerte de (5.2) están probados en abstracto desde el 22 nov (`lemma51`, `BC_strong`, `Roadmap/Lemma51*.lean`); falta ligar las matrices de Julia a los bloques `B_n(H)/(C_{(H,Y)})`. S₅ y S₆ siguen siendo solo certificados de la matriz de Julia.

## 2. Diagrama de dependencias (selección histórica; Mathlib se omite)

```mermaid
flowchart TD
  subgraph A["(a) núcleo"]
    Core --> Torsion --> Checker
  end
  subgraph B["(b) certificados"]
    Checker --> SDefs["Sparse/Defs"] --> SSound["Sparse/Soundness"] --> SBridge["Sparse/Bridge"]
    SBridge --> SparseSmall
    DSmall["Data/Sparse/{S3,S4,C2xS3}"] --> SparseSmall
    SparseSmall --> SparseInstances
    DBig["Data/Sparse/{A5,D5,D7,S5,S6}"] --> SparseInstances
    SparseSmall --> Instances
    DSnf["Data/Snf"] --> Instances
    SparseSmall --> InstancesC2S3
    DC2["Data/C2S3"] --> InstancesC2S3
    Checker --> Instances
    Checker --> InstancesC2S3
  end
  subgraph C["(c) definición de BC_n(G)"]
    Checker --> Presentation --> PresentedLattice
    Group["BC/Group"] --> Char["BC/Char"] --> Model["BC/Model"]
    Presentation --> Model
    Model --> Stage["BC/Stage"]
    Model --> Export["BC/Export"]
    Group --> Groups["BC/Groups"] --> GroupsS4["BC/GroupsS4C2S3"]
    Groups --> Tests["BC/Tests"]
    Model --> Tests
    PresentedLattice --> Clean["BC/Clean"]
    Model --> Clean --> Decl["BC/Declarative"]
    Char --> Side["BC/SideCondition"]
    PresentedLattice --> Side
    Model --> Facts["BC/SymbolFacts"]
    Side --> Facts
    Decl --> Facts
    Tests --> BC2S3["BC/BC2S3"]
    DBC3["Data/BCModelS3"] --> BC2S3
    Stage --> StC2["Stage/C2xS3 (gen)"]
    Stage --> StS4["Stage/S4 + S4Parts (gen)"]
    Presentation --> RowAgree["BC/RowAgree"]
    StC2 --> BC2C2S3["BC/BC2C2S3"]
    StS4 --> BC2S4["BC/BC2S4"]
    SSound --> BC2C2S3
    SSound --> BC2S4
    RowAgree --> BC2C2S3
    RowAgree --> BC2S4
    Tests --> AuditC8["BC/AuditC8"]
    GroupsS4 --> AuditC8
  end
  subgraph D["(d) Roadmap"]
    Mobius
    Core --> PresentedIso
    PresentedIso --> PsiS3
    BC2S3 --> PsiS3
    SSound --> PsiS3
    SparseInstances --> Thm52["Thm52Cross"]
    BC2S3 --> Thm52
    BC2C2S3 --> Thm52
    BC2S4 --> Thm52
  end
  subgraph E["(e) Modular"]
    Core --> Action --> Perm
    Core --> Reduction
    Chain
    Norton
    Perm --> MData["Modular/Data/{P2R2N2L2,P3R2N2L3}"]
    Chain --> MData
    Reduction --> MData
    MData --> MAudit["Modular/Audit"]
    Norton --> MAudit
  end
  subgraph F["(f) auditoría"]
    Instances --> NegativeTests
    Instances --> Axioms
    BC2S4 --> Axioms
    SparseInstances --> Axioms
    Facts --> Axioms
  end
```

Notas sobre el diagrama (comprobadas con las líneas `import` de cada archivo):
* Importados por la raíz `SNFCert.lean` (directa o transitivamente) **todos** los de arriba excepto: `NegativeTests.lean` (ahora en `SNFCertTests.lean`, segundo objetivo por defecto), `BC/StageGen.lean` (generador, no confiable), `BC/Dump.lean`, `BC/AuditC8Main.lean` (drivers de línea de comandos), `Toy.lean`, `Spike/*` y `Modular/Data/P2R3N3L2.lean`.
* `Axioms.lean` además importa `InstancesC2S3`, `BC2S3`, `BC2C2S3`, `Clean`, `Declarative`, `SideCondition` ; también importa `BC/BC2A5.lean`, los módulos `BC/StageF/{S4,C2xS3}/Glue.lean` y `Cert/Target.lean`.
* `Mobius.lean`, `Chain.lean`, `Norton.lean` solo importan Mathlib.

## 3. Tabla: archivo · propósito · declaraciones clave · confianza · tiempo

**Leyenda de confianza.** **T** = parte de la base de confianza (enunciados/definiciones que tú debes revisar; incluye los `REVIEW:`) · **P** = prueba: el kernel la verifica, solo hay que confiar en su enunciado · **D** = datos generados, no confiables (el kernel los re-verifica) · **Gen** = generador/impresor no confiable · **Test** = prueba/auditoría que ningún teorema usa · **—** = fuera del build.
**Tiempos.** `M` = medido por mí en esta sesión (`lake build SNFCert.<módulo>` con las dependencias ya compiladas, contenedor de 4 núcleos, caché de Mathlib caliente; incluye ≈ 11–12 s fijos de importar Mathlib). `R1` = tomado de `docs/reports/R1_lean_perf.md` / `R1_data/build_profile_after*.tsv` (estado posterior a R1; esas tablas mezclan estados de máquina distintos, úsalas como orden de magnitud). `—` = no medido.

### (a) Núcleo
| archivo | propósito (1 frase) | declaraciones clave | conf. | tiempo |
|---|---|---|---|---|
| `Core.lean` | `rowSpan`, `Coker`, `IsDiagRect`, `diagEntry`, `freeRank`, `torsionInvariants` y **Teorema 1** | `cokerEquivPiZMod` `:142`, `coker_equiv_pi_zmod` `:157`, `rowSpan_diag` `:112` | T (enunciados) + P | ≈ 10 s R1 |
| `Torsion.lean` | **Teorema 2**: separar parte libre y de torsión | `cokerEquivFreeTorsion` `:145`, `coker_equiv_free_prod_torsion` `:154` | T (enunciado) + P | 14 s M |
| `Checker.lean` | `toMat`, `WF`, `Certificate.check`, solidez | `toMat` `:22`, `Certificate.check` `:57`, `check_spec` `:77`, `Certificate.sound` `:91` | T (`toMat`, `check`) + P | 13 s M |

### (b) Certificados y checkers
| archivo | propósito | declaraciones clave | conf. | tiempo |
|---|---|---|---|---|
| `Sparse/Defs.lean` | matrices dispersas como listas de filas; producto con árbol de Braun | `SparseMat.toMat` `:42`, `mulS` `:120`, `idS`, `diagS` | T (`toMat`, `diagS`) | 13 s M |
| `Sparse/Soundness.lean` | `toMat_mulS`; `SparseCertificate.check`/`sound` | `toMat_mulS` `:157`, `check` `:340`, `sound` `:375`, `sound_of_invariants` `:390` | T (estructura `SparseCertificate`, `REVIEW` `:303`) + P | 14 s M |
| `Sparse/Bridge.lean` | del disperso al `Certificate` denso (R1) | `toDense` `:26`, `check_of_dense` `:39` | P | 12 s M |
| `SparseSmall.lean` | certificados dispersos S₃, S₄, C₂×S₃ | `S4_sparse_group` `:79`, … | P (+ datos D) | 22 s M |
| `SparseInstances.lean` | A₅, D₅, D₇, S₅, S₆; igualdad con los datos densos; pruebas negativas | `S6_sparse_group` `:186`, `S3_sparse_eq_dense` `:192`, `S6cert_corrupt_check` `:242` | P (+ D) | ≈ 36 s R1 |
| `Instances.lean` | S₃, S₄ densos (R1: desde lo disperso) | `S3_check` `:130`, `S3_group` `:183`, `S4_group` `:197` | T (enunciados fijados) + P | 38 s M |
| `InstancesC2S3.lean` | C₂×S₃ denso | `C2S3_check` `:86`, `C2S3_group` `:108` | T + P | 47 s M |
| `Data/Snf.lean` | listas densas S₃, S₄ | `Data.S3.A`, `Data.S4.A`, … | D | ≈ 18 s R1 |
| `Data/C2S3.lean` | densas C₂×S₃ | `Data.C2xS3.A`, … | D | ≈ 22 s R1 |
| `Data/BCModelS3.lean` | densas del modelo `BCModel 2 s3E` (26×11) | `Data.BCModelS3.A` | D | 14 s M |
| `Data/Sparse/{S3,S4,C2xS3,A5,D5,D7,S5,S6}.lean` (8 archivos, 87–2915 líneas) | datos dispersos de las matrices de Julia | `A U V Uinv Vinv T d` | D | 9–36 s R1 (S₆ ≈ 36 s, resto ≈ 9–14 s) |
| `Data/Sparse/BCModel{S4,C2xS3}.lean` | datos dispersos de los certificados del modelo `BC` | idem | D | ≈ 33 s / 19 s R1 |

### (c) Definición de `BC_n(G)`
| archivo | propósito | declaraciones clave | conf. | tiempo |
|---|---|---|---|---|
| `Presentation.lean` | grupos presentados por filas dispersas, `relMatrix`, `dropTrivialRows` | `relMatrix` `:33`, `PresentedGroup` `:39`, `dropTrivialRows` `:53`, `equiv_of_check` `:88` | T (definiciones) + P | 13 s M |
| `PresentedLattice.lean` | el grupo solo depende del retículo de filas (C9 T1) | `rowSpan_relMatrix` `:42`, `rowLattice_dropTrivialRows` `:184` | P | 14 s M |
| `BC/Group.lean` | `GroupEnum`, tabla, subgrupos, centralizador, exponente | `GroupEnum` `:63`, `tab` `:74`, `subgroups` `:152`, `ysOf` `:172`, `tab_spec` `:185` | **T** (`REVIEW`) + P | 14 s M |
| `BC/Char.lean` | caracteres como listas de valores mod `D` | `isHom` `:76`, `chars` `:85`, `charSpan` `:39` | **T** | 13 s M |
| `BC/Model.lean` | **modelo ejecutable**: símbolos, (C), (V), (B2), `BCModel` | `Sym` `:23`, `symbols` `:76`, `relB2` `:113`, `relationRows` `:139`, `BCModel` `:148` | **T** (`REVIEW`) | 13 s M |
| `BC/Clean.lean` | el modelo con relaciones sin limpiar (C9 T1) | `BCModel.equivRaw` `:41` | P | 13 s M |
| `BC/Declarative.lean` | las relaciones como conjuntos con cuantificadores (C9 T2) | `declRels` `:127`, `lattice_decl` `:363`, `BCModel.equivDecl` `:374` | **T** (`REVIEW`) + P | 14 s M |
| `BC/SideCondition.lean` | aritmética de la condición lateral de (B2) (C9 T3) | `zmod_graph` `:58`, `mem_charSpan_iff` `:436` | P | 14 s M |
| `BC/SymbolFacts.lean` | el modelo está bien portado; `side_condition_iff` | `isGroupTab` `:35`, `subgroups_spec` `:321`, `side_condition_iff` `:423`, `equivDeclP` `:491` | **T** (`REVIEW` `:448-465`) + P | 13 s M |
| `BC/Groups.lean`, `BC/GroupsS4C2S3.lean` | `GroupEnum` de S₃, C₃, C₄, D₅; S₄, C₂×S₃ (el 2º, GENERADO) | `s3E` `Groups:28`, `s4E` `GroupsS4C2S3:42`, `c2s3E` `:64` | T (listas) + P (`complete`, `nodup`) | 12 s M / ≈ 17 s R1 |
| `BC/Export.lean`, `BC/Dump.lean` | impresores de símbolos/matriz | `symbolLines`, `relationText` | Gen | 12 s M / — |
| `BC/Tests.lean` | pruebas de tamaño y de que la tabla es de grupo | `isGroupTable`, `thetaEquivOK` | Test | 24 s M |
| `BC/BC2S3.lean` | `BC₂(S₃) ≃ ℤ/2` (denso, C2) | `S3_rows_dense` `:24`, `BC2_S3` `:52` | P | 22 s M |
| `BC/Stage.lean` | lemas pegamento del cálculo por etapas (C7) | `subgroups_stage` `:49`, `relationRows_stage` `:160` | P | 12 s M |
| `BC/StageGen.lean` | generador de literales | `main` | Gen (no importado) | — |
| `BC/Stage/C2xS3.lean` (2326 líneas) | literales + `computation = literal` (GENERADO) | `rows_eq`, `symbols_eq` | D + P | ≈ 57 s R1 |
| `BC/Stage/S4.lean` + `S4Parts/{Lits,A1,A2,A3,B,C}.lean` (7494 líneas en `Lits`) | ídem para S₄, partido en 6 partes + pegamento (R1) | `rows_eq`, `rows_length` | D + P | ≈ 136 s de pared, ≈ 340 s de CPU, R1 |
| `BC/RowAgree.lean` | comparar filas del modelo con el dato ordenado | `rowsAgree` `:36`, `relMatrix_eq_of_rowsAgree` `:53` | P | 12 s M |
| `BC/BC2C2S3.lean`, `BC/BC2S4.lean` | `BC₂(C₂×S₃)`, `BC₂(S₄)` probados desde el modelo (C7) | `BC2_C2S3` `:93`, `BC2_S4` `:79` | P | ≈ 15 s / ≈ 19 s R1 |
| `BC/AuditC8.lean`, `BC/AuditC8Main.lean` | re-enumeraciones del grupo (independencia del orden, empírica) | `reorderEnum` `:19` | Test (el 2º no importado) | ≈ 13 s R1 / — |

### (d) Roadmap
| archivo | propósito | declaraciones clave | conf. | tiempo |
|---|---|---|---|---|
| `Roadmap/Mobius.lean` | `Ψ`/`Φ` inversas en cualquier poset finito; Weisner; Lema 2.1 del paper; `μ` por intervalo | `phi_psi` `:76`, `weisner_inf` `:164`, `lemma_2_1` `:189`, `mu_map` `:218` | P (sin `REVIEW`) | 4 s M |
| `Roadmap/Thm52Cross.lean` | isomorfismo abstracto entre la matriz de Julia y `BCModel` (S₃, S₄, C₂×S₃) | `thm52_S3_iso_BCModel` `:41` | P | — (depende de `BC2S4`, no medido) |
| `Roadmap/PresentedIso.lean` | isomorfismo de grupos presentados por certificado | `cokerEquivOfCert` `:46` | P | 13 s M |
| `Roadmap/PsiS3.lean`, `PsiS3Data.lean` (GENERADO) | `Ψ` explícito para S₃, n=2 | `thm52_S3_psi_iso` `:63` | P + D | 22 s M |

### (e) Modular
| archivo | propósito | declaraciones clave | conf. | tiempo |
|---|---|---|---|---|
| `Modular/Action.lean` | Certificado A: acción bien definida sobre `Coker R` | `actionMap` `:35`, `actionEquiv` `:77` | P (`REVIEW` `:68`) | 13 s M |
| `Modular/Perm.lean` | Certificado A barato para permutaciones | `certA_of_perm` `:40` | P | 13 s M |
| `Modular/Reduction.lean` | `M ⊗ 𝔽_ℓ` como `K^d` explícito | `reductionEquiv` `:53` | P (`REVIEW` `:49`) | 13 s M |
| `Modular/Chain.lean` | Certificado B: cadenas de submódulos | `chainSub_invariant` `:52`, `finrank_chainSub_top` `:103` | P (`REVIEW` `:38`) | 12 s M |
| `Modular/Norton.lean` | criterio de irreductibilidad de Norton sobre un cuerpo | `norton` `:50`, `norton_adjoin` `:120` | P (`REVIEW` `:44`) | 13 s M |
| `Modular/Data/{P2R2N2L2,P3R2N2L3}.lean` | instancias generadas | `aut0`, `chain0`, `dims` | D + P | 13 s M / 50 s M |
| `Modular/Data/P2R3N3L2.lean` | tercera instancia | — | D, **no importada** | — |
| `Modular/Audit.lean`, `Modular/All.lean` | `#print axioms`; agregador | — | Test | 12 s M |

### (f) Auditoría, pruebas y Fase 0
| archivo | propósito | declaraciones clave | conf. | tiempo |
|---|---|---|---|---|
| `Axioms.lean` | `#print axioms` de los teoremas principales | — | Test | no ejecutado completo por mí (depende de `BC2S4`) |
| `NegativeTests.lean` | certificados corruptos se rechazan; casos borde | `check_eq_true_iff` `:58`, `mutA_rejected` `:99` | Test | 17 s M |
| `Toy.lean` | ejemplo 2×2 de la Fase 0 | `toyEquiv` `:81` | — (no importado) | — |
| `Spike/Lists.lean`, `Spike/Checks.lean`, `Spike/Experiments/*` (12 archivos) | experimentos de rendimiento de la Fase 0 | `check` | — (no importados; único `native_decide` del repo) | — |

## 4. Orden de lectura recomendado

**Si tienes 1 hora.**
1. Este README §1 y [trust_map.md](trust_map.md) §0–1 (15 min).
2. `Core.lean:26-52` (definiciones) y `:142-165` (Teorema 1); `Checker.lean:48-97` (15 min). Explica en voz alta la prueba de [a_core.md](a_core.md).
3. `Instances.lean:183-208` y `SparseSmall.lean:28-60` (patrón de una instancia) (10 min).
4. [defense_questions.md](defense_questions.md) preguntas 1–11 y 17 (15 min). Las dos ideas a llevarte: *el kernel verifica una igualdad de matrices; los enunciados no dicen nada de `BC_n(G)`.*

**Si tienes 1 día.** Lo anterior más:
1. `Sparse/Defs.lean` y `Sparse/Soundness.lean:300-406` (`REVIEW:` incluidos) — [b](b_certificates.md).
2. **Todo `BC/Model.lean`** (151 líneas) con el paper §4 al lado, `BC/Char.lean:70-101`, los `REVIEW:` de `BC/Group.lean`. Esta es la lectura más importante: es la única parte donde un error silencioso falsea el significado ([c](c_bc_definition.md)).
3. `BC/BC2S3.lean` entero; `PresentedLattice.lean:184`; los enunciados (no las pruebas) de `Declarative.lean` y `SymbolFacts.lean:423`.
4. `NegativeTests.lean:74-133` y [f](f_audit_tests_spikes.md).
5. [trust_map.md](trust_map.md) completo y [defense_questions.md](defense_questions.md) completo. Los informes `docs/reports/C8_bc_audit.md` §0, §7, §8 y `C9_bc_foundations.md` "Honest list".

**Si tienes 1 semana.** Además:
1. Las pruebas: `Torsion.lean` (contabilidad de índices), `Sparse/Soundness.lean:20-300` (`val_addRowF`, `get_ofList`, `toMat_mulS`), `SideCondition.lean:58-130` (`zmod_graph`) y `:436-516`, `SymbolFacts.lean:35-330`.
2. El cálculo por etapas: `BC/Stage.lean`, un ejemplo de `BC/Stage/C2xS3.lean`, `BC2S4.lean` — [c §9](c_bc_definition.md).
3. `Roadmap/*` y `docs/reports/R4_formal_roadmap.md`; `Modular/*` y `docs/reports/R6_modular_certificates.md`; `Toy.lean` en la pizarra.
4. Reproducir: `bash scripts/cloud_bootstrap.sh`, `lake build SNFCert.<módulo>` **uno a la vez** (los módulos pesados `BC.Stage.S4`, `Instances`, `InstancesC2S3` no deben correr en paralelo con otros en una máquina de 15 GB, `tasks/R0_common.md`), `python3 scripts/timeit.py 600 SNFCert/X.lean`.
5. Leer el paper §2–§5 contra `Model.lean` y `Declarative.lean` y decidir, con tus palabras, si `docs/spec/bc_definition.md` §1 es la definición del paper (nadie más puede hacerlo por ti).

## 5. Verificación realizada para esta guía

Registro histórico de la sesión original, no repetido en esta actualización documental: ejecutado en aquel contenedor (4 núcleos, 15 GB), un módulo a la vez, sin ningún `lake build` completo y sin tocar ningún `.lean`:

1. `bash scripts/cloud_bootstrap.sh` → `bootstrap OK: Lean (version 4.35.0, …)`; caché de Mathlib descargada (9031 archivos) y `lake build SNFCert.Core` verde.
2. `lake build SNFCert.<M>` (código de salida 0) para estos 36 módulos, en este orden: `Torsion, Checker, Sparse.Defs, Sparse.Soundness, Sparse.Bridge, Presentation, PresentedLattice, BC.Group, BC.Char, BC.Model, BC.Clean, BC.Declarative, BC.SideCondition, BC.SymbolFacts, BC.RowAgree, BC.Stage, Roadmap.Mobius, Roadmap.PresentedIso, Modular.{Action,Perm,Chain,Reduction,Norton}, Modular.Data.{P2R2N2L2,P3R2N2L3}, Modular.Audit, BC.Groups, BC.Tests, BC.Export, Data.BCModelS3, BC.BC2S3, Roadmap.PsiS3, SparseSmall, Instances, InstancesC2S3, NegativeTests`. (Un intento adicional falló por escribir mal el nombre del módulo `Roadmap.PsiS3Data`.) Detuve la secuencia antes de `Axioms` (que arrastra `BC.Stage.S4` y casi todo el build).
3. **No compilé** (se citan los números de R1/C7): `BC.Stage.C2xS3`, `BC.Stage.S4*`, `BC.BC2C2S3`, `BC.BC2S4`, `BC.AuditC8`, `SparseInstances`, `Roadmap.Thm52Cross`, `Axioms`, los `Data/Sparse/*` grandes, `Modular/Data/P2R3N3L2` (no importado). Para ellos todo lo dicho viene de leer el código y de los informes.
4. `lake env lean` sobre un archivo de comprobación (en el *scratchpad* de la sesión, no en el repositorio) con `#print axioms` y `#check`. Resultado: **`[propext, Classical.choice, Quot.sound]`** para `coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`, `Certificate.sound`, `S3_group`, `S4_group`, `C2S3_group`, `SparseCertificate.sound`, `S3_sparse_group`, `S4_sparse_group`, `C2xS3_sparse_group`, `BC2_S3`, `thm52_S3_psi_iso`, `side_condition_iff`, `mem_charSpan_iff`, `subgroups_spec`, `BCModel.equivDeclP`, `BCModel.equivDecl`, `BCModel.equivRaw`, `rowLattice_dropTrivialRows` y `NegativeTests.mutA_rejected`. Además los `#print axioms` que el propio build imprimió: `Roadmap/Mobius.lean:248-254` (7 teoremas) y `Modular/Audit.lean` (13 declaraciones), todos con los tres axiomas estándar. `#check` confirmó los enunciados de `SparseCertificate.sound`, `BC2_S3`, `GroupEnum.tab_spec` y `side_condition_iff` tal como se citan.
5. `grep -rn "native_decide\|sorry" SNFCert` (con `--include=*.lean`): solo `SNFCert/Spike/Experiments/TestListsS4native.lean`.
6. Los números `archivo:línea` y los tiempos proceden de la rama histórica indicada arriba; los identificadores y rutas se contrastaron con el código actual sin ejecutar Lean. Los números históricos de línea pueden haberse desplazado.

**Notas sobre los tiempos `M`.** Son de un único proceso por módulo y contienen ≈ 11–12 s de importar Mathlib. Los de `Instances` (38 s), `InstancesC2S3` (47 s), `SparseSmall` (22 s) y `Roadmap.PsiS3` (22 s) **incluyen compilar sus archivos de datos** (`Data.Snf`, `Data.C2S3`, `Data.Sparse.{S3,S4,C2xS3}`, `PsiS3Data`), que se construyeron por primera vez dentro de esas llamadas. `Modular.Data.P3R2N2L3` (50 s) es casi todo kernel (matrices 24×24 sobre `ZMod 3`). `Roadmap.Mobius` (4,5 s) importa solo partes de Mathlib. Para S₄, `R1` indica ≈ 136 s de pared.

## 6. Cosas que la guía observó y que conviene saber

* **Docstrings obsoletos** (no afectan a la corrección): `BC/Model.lean:70` dice `H != [1]` pero el código es `H != [T.one]` (C8-F4); `BC/Declarative.lean:17` menciona `BCModel_equiv_decl`, el nombre real es `BCModel.equivDecl` (`:374`).
* **`Modular/Data/P2R3N3L2.lean` no está importado** por `Modular/All.lean` ni por la raíz: no se compila en `lake build` (`NO VERIFICADO` si compila).
* **Dos nociones de "fila dispersa"**: `SparseRow` (`Presentation.lean:23`, columnas repetidas se suman, sin orden) y `Sparse.SRow` (`Sparse/Defs.lean:28`, con `WF`: columnas estrictamente crecientes, valores no nulos). No confundirlas.
* **Dos matrices para el mismo grupo**: la de Julia (Teorema 5.2; 10×7 para S₃) y la del modelo (`BCModel`; 26×11 para S₃, 542×107 para S₄). `Roadmap/Thm52Cross.lean` y `Thm52CrossMore.lean` las relacionan por isomorfismos de grupos para S₃, S₄, C₂×S₃, A₅, D₅ y D₇; en D₅/D₇ el modelo usa tablas de `data/crossmore/`.
* Cifras de tiempo: dependen mucho de la máquina; R1 advierte que ≈ 400 s de los 1198 s del build secuencial son el coste fijo de importar Mathlib por módulo.
