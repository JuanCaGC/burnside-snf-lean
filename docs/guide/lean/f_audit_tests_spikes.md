# Familia (f) — `Axioms`, `NegativeTests`, `Toy`, `Spike/*` (auditoría, pruebas negativas y material de la Fase 0)

> Guía en español; código en inglés. `archivo:línea` leído en la rama `claude/fervent-edison-6xfg1x`. Mapa general: [README.md](README.md).

Nada de esta familia entra en las hipótesis de un teorema principal. `Axioms` está importado por la raíz (`SNFCert.lean`); desde el 11 nov 2026 `NegativeTests` y los tests negativos y de comandos están importados por `SNFCertTests.lean` (segundo objetivo por defecto) y no por la raíz, de modo que `lake build` los sigue incluyendo y los recompila cuando corresponde; `BC/Tests.lean` y `BC/AuditC8.lean` siguen importados por la raíz;
`Toy` y `Spike/*` **no** lo están (se compilan solo a mano con `lake env lean`).

---

## `SNFCert/Axioms.lean` — auditoría de axiomas

Importa `Instances`, `InstancesC2S3`, `BC.BC2S3`, `SparseInstances`, `BC.BC2C2S3`, `BC.BC2S4`, `BC.Clean`, `BC.Declarative`, `BC.SideCondition`, `BC.SymbolFacts` ; también importa `BC.BC2A5`, `BC.StageF.S4.Glue`, `BC.StageF.C2xS3.Glue` y `Cert.Target` (`Axioms.lean:1-14`).
Contiene solo comandos `#print axioms` (no declara nada). Lo esperado: `propext, Classical.choice, Quot.sound`.

| bloque | líneas | teoremas auditados |
|---|---|---|
| núcleo | `:17-22` | `coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`, `Certificate.sound`, `S3_group`, `S4_group`, `C2S3_group` |
| checker disperso (C1) | `:25-38` | `Sparse.toMat_mulS`, `SparseCertificate.sound`, `sound_of_invariants`, `S3/S4/C2xS3/A5/D5/D7/S5/S6_sparse_group`, `S4cert_corrupt_check`, `S6cert_corrupt_check`, `BC.BC2_S3` |
| por etapas (C7) | `:41-46` | `BC2_C2S3`, `Stage.C2xS3.rows_eq/symbols_eq`, `BC2_S4`, `Stage.S4.rows_eq/symbols_eq` |
| fundamentos BC (C9) | `:49-63` | `rowLattice_dropTrivialRows`, `rowSpan_relMatrix`, `coeff_normalize`, `BCModel.equivRaw`, `GTab.lattice_decl`, `BCModel.equivDecl`, `mem_charSpan_iff`, `zmod_graph`, `side_condition_iff`, `subgroups_spec`, `closure_spec`, `symbol_spec`, `GroupEnum.isGroupTab`, `declRelsP_eq`, `BCModel.equivDeclP` |

Además audita el cálculo rápido y A₅ (líneas 65–78) y los lemas de `target`/modo estricto (80–84). `ci/AxiomsExtra.lean` añade, entre otros, el puente general y los corolarios abstractos. `scripts/ci.sh` tiene **14 gates**; incluye cobertura de `REVIEW:`, tercer oráculo y dependencias de datos.

**Lo que NO está en `Axioms.lean`:** los `#print axioms` de `Roadmap/*` (están al final de cada archivo: `Mobius.lean:248-254`, `Thm52Cross.lean:63-65`, `PsiS3.lean:75`), los de `Modular/*` (`Modular/Audit.lean`) ni `NegativeTests` (`NegativeTests.lean:307-319`, "Axiom audit of the tests").
El listado de salida de `#print axioms` de R1 está en `docs/reports/R1_data/axioms_after_step{2,3,6}.txt` (incluye los casos `[propext]` solamente de los teoremas `*_corrupt_check` y algunos `decide`).

## `SNFCert/NegativeTests.lean` (319 líneas) — pruebas negativas (tarea C5)

**Idea.** Un checker que nunca dice `false` también pasaría todas las pruebas positivas. Aquí se **corrompe** el certificado real de S₃ (10×7) en una entrada a la vez y se demuestra, por `decide +kernel`, que `check = false`, indicando qué conjunto falla (tabla en el encabezado, `NegativeTests.lean:4-30`).

| sección | líneas | contenido |
|---|---|---|
| ayudantes (no confiables) | `:40-68` | `setEntry` (`:43`), `bump` (`:47`) suma 1 a una entrada; **`check_eq_true_iff`** (`:58`), `check_eq_false_of` (`:63`) |
| 0. control positivo | `:70` | `control_S3 : S3cert.check = true` |
| 1. una matriz corrupta cada vez | `:74-133` | `mutA/mutU/mutV/mutDdiag/mutDoff/mutUinv/mutVinv` (`:77-89`); `mutations_keep_shape` (`:92`); `mut*_rejected` (`:99-105`); `mut*_which` (`:108-132`: cuáles conjuntos fallan y cuáles siguen verdaderos) |
| 2. solo falla `IsDiagRect` | `:136-157` | `Dbad`, `mutDiagOnly` (`D'` no diagonal pero *consistente*: `A' := Uinv D' Vinv`), `mutDiagOnly_rejected` (`:153`) |
| 3. `U` "unimodular" falsificada | `:159-176` | `forged_U_has_no_inverse` (`:165`), `forged_certificate_rejected` (`:172`) |
| 4. glue de `toMat`/`WF` | `:178-193` | `toMat` rellena/trunca en silencio; solo `WF` lo detecta |
| 5. casos borde | `:195-293` | `c00 (m=n=0)`, `c02 (m=0<n=2)`, `c20`, `c13 (ℤ²×ℤ/2)`, `c21`, matriz cero, `[-3]` (ℤ/3), `[-1]` (trivial), orientación filas/columnas (`cRow`, `cCol`, `rowSpan` semántico) |
| 6. cadena de divisibilidad | `:295-305` | `cNoChain.check = true` pero `cNoChain.checkSmith = false` (y `torsionInvariants = [2,3]`) |
| auditoría de axiomas | `:307` | `#print axioms` de las pruebas |

**Valor para tu defensa:** responde "¿no es el checker trivialmente verdadero?" (Q15 en `defense_questions.md`), "¿están bien tratados `m ≠ n`, signos y orientación?" (sección 5).
**Qué NO creer:** que prueben la corrección del checker en general (eso es `Certificate.sound`); solo muestran que *estas* corrupciones se rechazan.

## `SNFCert/Toy.lean` (95 líneas) — juguete de la Fase 0, NO importado

`A = !![2,4;6,8]`, `U = !![1,0;3,-1]`, `V = !![1,-2;0,1]`, `D = !![2,0;0,4]` (`Toy.lean:21-24`), `UAV : U*A*V = D` (`:26`), `detU : U.det = -1`, `detV : V.det = 1` (`:27-28`, aquí sí se evalúa `det` porque es 2×2),
y `toyEquiv : (Fin 2 → ℤ) ⧸ rowSpan A ≃+ Π i, ZMod |d i|` (`:81`). Reproduce la estructura de la prueba del Teorema 1 con un caso concreto (`rowSpan_mul_left` `:31`, `rowSpan_mul_right` `:44`, `vecMulEquiv` `:55`, `rowSpan_diagonal` `:66`).
Está en el namespace `SNFCert.Toy` y define su propio `rowSpan` (no usa `Core`). **Útil para explicar la prueba en la pizarra con números concretos**; no es parte del resultado.

## `SNFCert/Spike/*` — experimentos de la Fase 0, NO importados

* `Spike/Lists.lean` (21): checker ingenuo sobre `List (List Int)` (`dot`, `transpose`, `mul`, `ident`, `check`).
* `Spike/Checks.lean` (20): `S3_checks`, `S4_checks` (`decide +kernel`) y `#print axioms` de ambos y de `Toy.toyEquiv`.
* `Spike/Experiments/*.lean` (12 archivos de 3-7 líneas): comparan `rfl`, `decide`, `decide +kernel`, `native_decide` (solo `TestListsS4native.lean`) y la igualdad de `Matrix` de Mathlib en S₃ y S₄, más `TestDetS3.lean` (`(toMat 7 7 V).det = 1`, que **falla** en el kernel por recursión profunda). Origen de la tabla de tiempos de `NOTES.md` ("Timings").
* **Único uso de `native_decide` en todo el repositorio** (`grep`): `Spike/Experiments/TestListsS4native.lean`. No está en el build; la regla 1 de CLAUDE.md lo prohíbe para todo módulo alcanzable desde `SNFCert.lean`.

## Qué revisar tú
* Que `#print axioms` de tus teoremas finales (`Axioms.lean`) siga mostrando solo los tres axiomas: es lo que dices en la defensa.
* Que entiendas por qué `Matrix.det` no se evalúa (Leibniz) y por qué se usa la inversa por la derecha (`Spike/Experiments/TestDetS3.lean` y `NOTES.md`).
