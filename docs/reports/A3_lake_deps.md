# Task A3 — Lake tracks the data files read by `#snf_cert` / `#bc_cert` / `#bc_auto`

Branch `claude/a3-lake-deps-6be918`. Labels: **MEASURED** (I ran it, command given), **READ** (from Lake's source in the toolchain, not run in isolation), **NOT DONE**.
AI-written (Claude); nothing here changes a theorem statement.

## 0. Result in one paragraph
Before: editing only a `.cert`/`.group`/`certs/*.txt` file left the importing module's `.olean` stale (**MEASURED**, §3, negative control).
Now: every file read by a command in the main package and in `experiments/downstream` is declared as an `input_file`/`input_dir` in the lakefile and listed in `needs` of the
`lean_lib` that contains the reading module; changing **one byte** of such a file rebuilds the modules of that library, an unchanged file does not (**MEASURED**, `scripts/test_lake_data_deps.py`).
Two CI gates were added (`scripts/check_data_deps.py`, static; `scripts/test_lake_data_deps.py`, behavioural). `bash scripts/ci.sh`: all gates pass (§6).
Limits (honest): the granularity is **the library** (Lake design), `#bc_auto`'s cache directory and its producer scripts are not tracked, and the mechanism depends on **declaration order** of the libs in `lakefile.toml` (§2.3).

## 1. Options investigated (READ: `~/.elan/toolchains/leanprover--lean4---v4.35.0/src/lean/lake`)
| option | what I found | verdict |
|---|---|---|
| `lean_lib.extraDepTargets` | deprecated alias of `needs` (`Lake/Config/LeanLibConfig.lean:70`) | not used |
| `lean_lib.needs = ["@/name"]` + `[[input_file]]`/`[[input_dir]]` | `LeanLib.recBuildExtraDepTargets` (`Lake/Build/Library.lean:163`) mixes the jobs of `needs` into `lib.extraDep`; `Module.recFetchPreSetup` (`Lake/Build/Module.lean:568-603`) awaits `mod.lib.extraDep` and mixes its trace into `depTrace` of **every module of that library**. `input_file`/`input_dir` hash the content (`text = false` ⇒ bytes; `input_dir` also notices added/removed files: `Lake/Build/Common.lean:815`). TOML syntax supported (`Lake/Load/Toml.lean:417-437`). | **chosen** |
| module-level `needs` | does not exist in Lake 4.35 (no field in `Module`/`LeanLibConfig` except the library one) | – |
| Lean-side tracking of `IO.FS` reads | none: `IO.FS.readFile` inside a command is invisible to Lake (and to `lean`'s `.ilean`/`.olean`). | – |
| `extraDep` of the package (`pkg.extraDep`) | would rebuild the **whole** package whenever a data file changes | rejected (too coarse) |

Consequence of the design: **granularity = library**. To keep rebuilds small the data-reading test modules were moved out of `SNFCertAudit` into three small libraries (lakefile globs only, **no module renamed, no statement changed**):

| lib | modules | `needs` |
|---|---|---|
| `SNFCertCertTests` | `Cert.TestSmall/Negative/Target/Edge/DataDep` | `certTestdata` (input_dir `SNFCert/Cert/testdata`), `certC2S3`, `certSnf` (input_files) |
| `SNFCertCertTestsLarge` | `Cert.TestS5/TestS6` | `certS5`, `certS6` |
| `SNFCertBCCmdTests` | `Lib.TestBCCmd/TestBCAutoCache/TestDataDep` | `goldenTests` (input_dir `tests/golden`) |

`text = false` on purpose: some fixtures are deliberately CRLF/NBSP/tab variants, a byte-level change must rebuild.
`SNFCertAudit` keeps `Axioms`, `NegativeTests*`, `AuditC8*`, `Lib.GroupTabTests` (they read no data file). `scripts/check_layers.py` knows the new libs (like Audit: may import anything).

## 2. Findings that were not obvious
### 2.1 The aggregate `SNFCert` lib claims every module (MEASURED)
`isBuildableModule` (`Lake/Config/LeanLibConfig.lean`) accepts a module if a root of the lib is a *prefix* of it and a glob matches the root; the aggregate has root `SNFCert`, so it claims **all** `SNFCert.*` modules, and `Package.findModule?` (`Lake/Config/Module.lean:58`) takes the **last** claiming lib (`findSomeRev?`). With my first attempt (new libs declared *before* the aggregate) `lake build SNFCert` built the test modules as members of the aggregate, **without** `needs`:
```
$ python3 …tr.py   # prints extraDep of .lake/build/lib/lean/SNFCert/Cert/TestEdge.trace after `lake build SNFCert`
extraDep: ['SNFCert/SNFCert:extraDep', [['@SNFCert:extraDep', '00000000000006bb']]]        # no data file in the trace
```
and after `lake build SNFCertCertTests` it flipped to `SNFCert/SNFCertCertTests:extraDep` with the three data entries (so the two commands also rebuilt each other's modules).
**Fix:** declare the libs with `needs` *after* the aggregate in `lakefile.toml` (comment there). After that `lake build SNFCert` (the default target, what CI runs) produces the trace with the data entries (MEASURED, same script).
### 2.2 Before/after (negative control, MEASURED)
Old lakefile (`git checkout lakefile.toml`), append one space to `SNFCert/Cert/testdata/edge_ok.txt`, `lake build SNFCert.Cert.TestEdge` → `Replayed SNFCert.Cert.TestEdge` (**stale**). With `needs` (and the probe in §3) the same edit gives `Built …`. (In the first experiment the changed file was invalid for the parser, and the rebuild *surfaced the error* that the stale `.olean` had been hiding: `#snf_cert: …edge_ok.txt: line 20: unexpected blank line`.)
### 2.3 Order dependence is fragile → checked
`scripts/check_data_deps.py` fails if a lib with `needs` is declared before the aggregate; the behavioural test would fail as well (MEASURED: moving the aggregate to the end makes the static check list ~190 uncovered references).

## 3. The experiment (MEASURED, `python3 scripts/test_lake_data_deps.py`, 67 s warm)
Probe modules: `SNFCert/Cert/TestDataDep.lean` (`#snf_cert` on `testdata/depcheck_snf.txt`, a copy of `edge_ok.txt`), `SNFCert/Lib/TestDataDep.lean` (`#bc_cert` on `tests/golden/depcheck.group|cert`, copies of the C3 files); in the downstream project `Downstream.Snf`, `Downstream.BC`. The "one byte" is the final newline (every format accepts its absence: `testdata/edge_nofinal_newline.txt`).
```
== main package (.)
   ok   nothing changed                              Cert.TestDataDep: not rebuilt, Lib.TestDataDep: not rebuilt
   ok   1 byte removed from depcheck_snf.txt         Cert.TestDataDep: REBUILT, Lib.TestDataDep: not rebuilt
   ok   depcheck_snf.txt restored                    Cert.TestDataDep: REBUILT, Lib.TestDataDep: not rebuilt
   ok   1 byte removed from depcheck.group           Cert.TestDataDep: not rebuilt, Lib.TestDataDep: REBUILT
   ok   depcheck.group restored                      Cert.TestDataDep: not rebuilt, Lib.TestDataDep: REBUILT
   ok   1 byte removed from depcheck.cert            Cert.TestDataDep: not rebuilt, Lib.TestDataDep: REBUILT
   ok   depcheck.cert restored                       Cert.TestDataDep: not rebuilt, Lib.TestDataDep: REBUILT
   ok   all restored, build again                    Cert.TestDataDep: not rebuilt, Lib.TestDataDep: not rebuilt
== downstream consumer (experiments/downstream)
   ok   nothing changed                              Downstream.Snf: not rebuilt, Downstream.BC: not rebuilt
   ok   1 byte removed from mine.cert                Downstream.Snf: REBUILT, Downstream.BC: REBUILT      # one library
   …
```
"restored ⇒ rebuilt again" holds because Lake keeps only the latest trace per module (no artifact cache enabled). Rebuild cost of the test libs (one `lake build SNFCert` after the first lakefile change): TestEdge 8.7 s, TestS5 9.5 s, TestSmall 9.7 s, TestTarget 10 s, TestNegative 11 s, TestS6 14 s, TestBCCmd 17 s (cumulative timestamps of a parallel build, not per-module CPU times).

## 4. Downstream consumer (`experiments/downstream/`) — what I found
* Its certificate paths (`Downstream/certs/mine.cert`, `Downstream/data/C3.*`) are relative to **its own package root**, which is the working directory of `lean` for its modules (MEASURED: the commands find the files; the scenario passes). So the downstream lakefile declares its own `input_dir`s (`Downstream/certs`, `Downstream/data`) and `needs` on its `Downstream` library (MEASURED in the table above). A user project must do the same for *its* data folders; the SNFCert package cannot do it for them (Lake offers no way to attach a data dependency to an *imported* module of another package).
* The SNFCert modules that downstream builds (Core: `Cert.Cmd` & co.) read no data files, so nothing in the dependency package needs tracking there. The test fixtures of SNFCert itself (`SNFCert/Cert/testdata`, `tests/golden`) are cwd-relative to the SNFCert root and are only read when SNFCert is the root package (the test libs are not built downstream; `run.sh` asserts that).
* `bash experiments/downstream/run.sh` and `test_gate.sh` still pass with the new `needs` (§6).
* NOT DONE: a downstream project that depends on SNFCert by git URL (not path) — same reasoning, not tested.

## 5. Cleanups from the audits (task part 2)
* **F2** (R6 over-claims) — reworded `docs/reports/R6_modular_certificates.md` §0 item 2 (Lean theorem general = PROVED; only 2 instances kernel-checked, no `GL_r(𝔽_p)` in Lean, no link to `BC`) and §6 Q2 (textbook fact not re-read ⇒ READ, not PROVED). §4.3 had already been relabelled COMPUTED by R8/A6.
* **F5** — `bash scripts/regen_stage.sh C2xS3 2` (MEASURED, ~10 s): `git diff` is exactly the 2 comment lines of the module docstring of `SNFCert/BC/Stage/C2xS3.lean`.
* **F8** — docstring of `lemma_2_1'` (`Roadmap/Mobius.lean`) no longer claims that the comparison with the subgroup lattice of `H` follows from `mu_map`; it says the instance is not proved. Docstring only, statement unchanged.
* **Layers** — `Roadmap/Thm52Cross`, `Roadmap/PsiS3`, `Roadmap/PsiS3Data`, `Roadmap/PresentedIso` are now listed in `SNFCertExamples` (globs only; `PresentedIso` imports only `Core`, `PsiS3Data` nothing, and nothing in Scale imports any of the four ⇒ no new violation; READ from their `import` lines). `scripts/check_layers.py` now lets an exact-module glob win over a `Roadmap.+` glob, so modules added later to `Roadmap/` (B6) need no change. `layers_known.txt`: 7 → 1 entries. **NOT DONE:** `Roadmap/BridgeS3 → BC.BC2S3` stays: `BridgeGeneral` and `SymBridgeS3` (B6) import `BridgeS3`, moving it would create new Scale → Examples violations; fixing it needs splitting `BridgeS3` (not a globs-only change).

## 6. CI
`bash scripts/ci.sh` — see the final table in the PR description. New gates: `data-file deps (static)` (<1 s) and `lake data-file rebuild test` (67 s with the downstream scenarios, ~25 s with `CI_SKIP_DOWNSTREAM=1`). `check_data_deps.py` negative controls (MEASURED): dropping `certS6` from `needs` → `PROBLEM … certs/s6_n2.txt … not covered`; moving the aggregate lib last → 187 problems.

## 7. What is NOT tracked / NOT DONE
* **Granularity** is the library, not the module (Lake). A change in `tests/golden` rebuilds the 3 modules of `SNFCertBCCmdTests` (≈ 17 s), a change in `certs/s5_n2.txt` rebuilds `TestS5`/`TestS6`.
* `#bc_auto`: the cache directory (`.lake/snfcert-cache`, written by the build itself) is deliberately *not* an input (it would loop); entries are re-verified by the kernel anyway. The producer scripts (`scripts/snf_py.py`, `scripts/julia/…`) are not tracked either: a changed producer changes what a cache MISS produces, not the correctness of an accepted theorem. `TestBCCmd` points `snfCert.cacheDir` at `tests/golden/cache` (covered by `goldenTests`).
* Commands used by files outside the Lake graph: `tests/lean/A6TargetAxiom.lean` (run by `lake env lean` in CI each time) and docstring examples (`check_data_deps.py` ignores comments/docstrings).
* Paths that exist only at run time (`.lake/snfcert-a2-test/*`) and deliberately missing files in the negative tests are listed by the script as "generated"/"absent", not checked.
* The static check recognises only string-literal paths; a path built by a Lean expression would be reported as "not checked" (none exists today).
* Windows / git-URL dependency / Reservoir packaging: not tested.
