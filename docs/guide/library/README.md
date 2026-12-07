# Guide to the library structure (`SNFCert` as a Lean package)

Estado canónico: [docs/STATUS.md](../../STATUS.md); prevalece sobre las notas históricas de esta guía.

Phase F1 of `docs/design/library.md` (§4, §9); provisional decisions in `docs/design/decisions.md` (D-L1: one package, several
`lean_lib`s defined by **module lists**, no file moved or renamed). Everything here is a *view* over the existing modules; no `.lean`
file was edited.

## 1. Libraries and where to read about their modules

| `lean_lib` (`lakefile.toml`) | modules | what it gives you | guide (Spanish) |
|---|---|---|---|
| `SNFCertCore` | `Core`, `Torsion`, `Checker`, `Sparse/{Defs,Soundness,Bridge}` | Theorem 1 and 2 (`coker_equiv_pi_zmod`, `coker_equiv_free_prod_torsion`), `Certificate`/`check`/`sound`, sparse checker | [a_core](../lean/a_core.md), [b_certificates](../lean/b_certificates.md) |
| `SNFCertPres` | `Presentation`, `PresentedLattice` | sparse relation rows, presented lattices | [c_bc_definition](../lean/c_bc_definition.md) |
| `SNFCertBC` | `BC/{Group,Char,Model,Groups,GroupsS4C2S3,Export,Tests,Clean,Declarative,SideCondition,SymbolFacts,RowAgree,Stage,StageGen}` | `GroupEnum`, `BCModel`, declarative form, staging framework | [c_bc_definition](../lean/c_bc_definition.md) |
| `SNFCertScale` | `Roadmap/*` (except the modules assigned to Examples below) | Möbius inversion, Theorem 5.2 (BC ≅ BC′), general bridge | [d_roadmap](../lean/d_roadmap.md) |
| `SNFCertExamples` | `Instances`, `InstancesC2S3`, `SparseSmall`, `SparseInstances`, `Data/*`, `BC/BC2S3`, `BC/BC2C2S3`, `BC/BC2S4`, `BC/BC2A5`, `BC/Stage/*`, `BC/StageF/*` | model computations for S₃, S₄, C₂×S₃, A₅; Julia-matrix certificates (including S₅/S₆); generated data | [b_certificates](../lean/b_certificates.md), [c_bc_definition](../lean/c_bc_definition.md) |
| `SNFCertResearch` | `Modular/*`, `Spike/*`, `Toy`, `BC/Dump` | modular certificates, phase-0 spikes, dump tool | [e_modular](../lean/e_modular.md), [f_audit_tests_spikes](../lean/f_audit_tests_spikes.md) |
| `SNFCertAudit` | `Axioms`, `NegativeTests`, `NegativeTestsC10`, `BC/AuditC8`, `BC/AuditC8Main` | axioms audit, negative tests, C8 audit | [f_audit_tests_spikes](../lean/f_audit_tests_spikes.md) |
| `SNFCert` | root `SNFCert.lean` | **aggregate** of the library (default target) | [lean/README](../lean/README.md) |
| `SNFCertTests` | root `SNFCertTests.lean` | aggregate of the negative and command tests (default target; not imported by `SNFCert.lean`) | [f_audit_tests_spikes](../lean/f_audit_tests_spikes.md) |

The table is a navigation summary; `lakefile.toml` also lists the command-test libraries and `SNFCertAbstractExamples`, `SNFCertCrossMore`, `SNFCertDpCerts`. `AbstractExamples.lean` transfers S₄/C₂×S₃/A₅ to the abstract definition; `Thm52CrossMore.lean` links A₅/D₅/D₇ to `BCModel`; `DpCerts` certifies the presentation `Q_p`, not `BC₂(D_p)`.

The module lists in `lakefile.toml` are the single source of truth for `scripts/check_layers.py` (it parses `lakefile.toml`); when you add a module, add it to
exactly one lib or CI fails ("not in any layer").

## 2. Layering

```
SNFCertCore  <  SNFCertPres  <  SNFCertBC  <  SNFCertScale
                                   ^               (Examples, Research, Audit sit on top; Examples/Research/Audit
                                   |                may import Core/Pres/BC, Audit anything, nothing imports Audit)
```
Rule (checked by `python3 scripts/check_layers.py`): a lib may import only libs at or below it (table in the script's docstring).
Known violations are listed in `scripts/layers_known.txt` and are **reported, not fixed**. Task A3 moved `Roadmap/Thm52Cross`, `Roadmap/PsiS3`
(+ `PsiS3Data`, `PresentedIso`) from Scale to Examples by editing `lakefile.toml` globs only (an exact-module glob wins over the
`Roadmap.+` glob in `check_layers.py`); one violation is left: `Roadmap/BridgeS3` (Scale) imports `BC/BC2S3` (Examples) and is imported by the
B6 modules (`BridgeGeneral`, `SymBridgeS3`), so it cannot move without splitting the file. `--strict` fails on it too.

**Data files read by the commands (A3).** `#snf_cert`, `#bc_cert`, `#bc_auto` read their files at elaboration time, which Lake cannot see.
A module that reads data files must live in a `lean_lib` whose `needs` lists the `input_file`/`input_dir` covering them (see the
`SNFCertCertTests`, `SNFCertCertTestsLarge`, `SNFCertBCCmdTests` libs and `experiments/downstream/lakefile.toml`); these libs must be
declared **after** the aggregate `SNFCert` lib. Gates: `scripts/check_data_deps.py`, `scripts/test_lake_data_deps.py`; details in
`docs/reports/A3_lake_deps.md`. For your own project: declare `[[input_dir]]`/`[[input_file]]` for the folder with your `.cert`/`.group` files and add
them to `needs` of your library (paths are relative to your package root, the working directory of `lean`).

## 3. Building a part

```
lake build                 # default targets: SNFCert (library) + SNFCertTests (tests)
lake build SNFCertCore     # only Core + its imports (Mathlib); no Data/Stage modules
lake build SNFCertPres     # + Presentation, PresentedLattice
lake build SNFCertBC       # + BC definition (no generated Stage/Data)
lake build SNFCertExamples # heavy: S4 staged proof, generated data
```
Heavy modules (`BC.Stage.S4*`, `Instances*`, `BC.BC2S4`) must not run in parallel with other builds on a 15–24 GB machine.
Libraries overlap by design in Lake's eyes (the aggregate `SNFCert` has root `SNFCert`, a prefix of everything); each module is in exactly one split lib.

## 4. Trust and CI

* `TRUST.md` (repo root): what is trusted, what is not, open gaps.
* `bash scripts/ci.sh`: **15 gates** — build, forbidden tokens, axioms, Python suites, certificate audit (independent, exact), layers, REVIEW coverage, third oracle, static data dependencies, producer/cache tests, target-axiom test, kernel-off test, downstream project, downstream negative test, data-file rebuild test. The axioms gate uses `scripts/axioms_gate.py` over `SNFCert/Axioms.lean`, `ci/AxiomsExtra.lean` and the build log; negative fixtures belong to `SNFCertTests.lean`, not the library root.
* `ci/github-actions-ci.yml`: the same gates as a GitHub Actions workflow. It is a **template** because the current token lacks the
  `workflow` scope (GitHub rejects pushes that add `.github/workflows/*`); copy it to `.github/workflows/ci.yml` to enable it.

## 5. API docs (doc-gen4)

Not generated yet. The standard recipe (Mathlib's own) is a **separate** Lake project that requires `doc-gen4` and this package, so the root
`lake-manifest.json` does not change: `docbuild/lakefile.toml` is that template. **Not run** (needs network, and the `doc-gen4` tag matching
toolchain `v4.35.0` is unverified). To try: `cd docbuild && lake update doc-gen4 && lake build SNFCert:docs`; output in
`docbuild/.lake/build/doc/`. The `REVIEW:` docstrings become the API pages, which is another reason to keep them accurate. No dependency was
added to the root package.

## 6. Open points for the student (not decided by agents)

* **D-L4 license / public repository** (README has a `TODO(student): license`; no `LICENSE` file was added).
* Final repository URL and release tag for the `require` snippet in the README.
* Whether Roadmap's imports of Examples (§2) should be removed by moving the cross-check theorems.

## 6. Using the library: `#bc_cert` / `#bc_auto`

Tutorial (Spanish): [tutorial_U2.md](tutorial_U2.md) — from a group table to a kernel-checked `BC_n(G) ≃ ℤ^f × Π ℤ/dᵢ`; the new modules live in `SNFCertCore` (`Cert/GroupFile`) and `SNFCertBC` (`Lib/BCCert`, `Lib/BCAuto`); tests `Lib/TestBCCmd` are in `SNFCertBCCmdTests` and imported by `SNFCertTests.lean`.

## 7. Matriz objetivo: `#snf_cert … target <término>` (tarea L6)

**Problema.** `#snf_cert "archivo" as T` demuestra un teorema sobre *la matriz que lee del archivo*. Si un productor no confiable
sustituye todo el certificado por el certificado coherente de otra matriz, el comando demuestra un teorema verdadero… sobre esa otra
matriz (auditoría independiente, `docs/reports/GPT_audit_library.md` §1). Con `target` **tú** fijas la matriz y el archivo sólo
aporta el testigo (el mismo patrón que `#bc_cert`: la tabla del usuario fija el modelo, el oráculo sólo propone `U, V, D`).

```lean
import SNFCert.Cert.Cmd
open SNFCert

def R : Matrix (Fin 2) (Fin 3) ℤ := !![2, -6, -2; 0, 6, 0]

#snf_cert "SNFCert/Cert/testdata/target_rect.txt" target R as R_group
-- R_group : Nonempty (Coker R ≃+ (Fin 1 → ℤ) × Π i : Fin [2, 6].length, ZMod ([2, 6].get i))
#snf_cert "SNFCert/Cert/testdata/target_rect.txt" dense target [[2, -6, -2], [0, 6, 0]] as R_group'   -- lista densa
#snf_cert "certs/snf_certificates.txt" block "S_3" target (SparseMat.toMat 10 7 miListaDispersa) as S3_group   -- datos dispersos: `SparseMat.toMat m n filas`
```

* El término es una `Matrix (Fin m) (Fin n) ℤ` (el enunciado habla de `Coker t`) o una `List (List ℤ)` con exactamente `m` filas de `n`
  entradas (el enunciado habla de `Coker (toMat m n t)`; `m`, `n` son la forma de tu lista, no un relleno con ceros). Si usas
  `!![…]` o una lista literal escribe el tipo cuando haga falta (`(!![…] : Matrix (Fin 2) (Fin 3) ℤ)`).
* El **kernel** demuestra `matriz del archivo = tu matriz` entrada por entrada (`decide +kernel`; sin `native_decide`, sin axiomas
  nuevos) y las formas de `A` (exactamente `m × n`). El teorema final no contiene el `A` del archivo.
* Con el prechequeo por defecto, un certificado de otra matriz da un mensaje que nombra la primera entrada distinta:
  `…the certificate is not for the target matrix: first differing entry (0,2): the certificate's A has 0, the target has -2`
  (o las dimensiones). Con `set_option snfCert.precheck false` rechaza el kernel (`the kernel rejected the check `the matrix of the
  certificate file equals the TARGET matrix …``) y no queda ninguna declaración. Pruebas: `SNFCert/Cert/TestTarget.lean`.
* **Archivos con varios bloques (A5).** `block "S_4"` valida **solo** ese bloque; el comando avisa con un `info` de los bloques que no
  validó. Se aceptan matrices `0 x n` y `m x 0`; `+2`, `−` Unicode y NBSP se rechazan; el título del bloque no es una premisa
  (`docs/spec/formats.md` «Política de formato»; pruebas `SNFCert/Cert/TestEdge.lean`).
* **Modo estricto** `… strict …` (con o sin `target`): además el kernel exige que la diagonal sea de Smith (`d₀ ∣ d₁ ∣ …`, todos `≥ 0`,
  ceros al final) y el enunciado pasa a ser `Nonempty (…) ∧ List.IsChain (· ∣ ·) T`: el kernel prueba la cadena de divisibilidad de `T`, **no la unicidad** de los factores invariantes. Sin `strict` (por defecto) `torsionInvariants` es una lista de factores cíclicos válida pero no necesariamente canónica
  (p. ej. `diag(2,3)`; el modo por defecto la acepta, `strict` la rechaza).
* Qué **no** hace: no demuestra que tu matriz sea la matriz de relaciones de `BC_n(G)`; para eso está `#bc_cert`/`#bc_auto`, donde la
  matriz sale del modelo. `target` sólo cierra el hueco «el archivo decide la matriz».

