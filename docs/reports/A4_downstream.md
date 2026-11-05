# A4 — SNFCert como paquete externo (`experiments/downstream/`)

Branch `claude/a4-downstream-e72265`. Labels: PROVED (kernel/build checked), MEASURED, READ (read in code/docs, not run), NOT DONE.

## What was built
`experiments/downstream/`: own `lakefile.toml` + `lean-toolchain` (copy of ours, v4.35.0) + `lake-manifest.json`,
`require SNFCert path "../.."`. Two modules:
* `Downstream/Snf.lean` — `import SNFCert.Cert.Cmd` only. Own matrix `[[1,2,3],[4,5,6]]` and own certificate
  `Downstream/certs/mine.cert` (hand-built, SNF `diag(1,3)`, `U*Uinv=1`, `V*Vinv=1` checked in Python). `#snf_cert … as M_plain`,
  `… target M as M_target` (term `def M`), `… dense target (!![…]) as M_dense`. **PROVED**: all three accepted by the kernel; `#print axioms`
  of `M_plain`, `M_target` = `[propext, Classical.choice, Quot.sound]`.
* `Downstream/BC.lean` — `import SNFCert.Lib.BCCert` (→ `BCGeneric`, `GroupTab`). `#bc_cert group "Downstream/data/C3.group" n 2 cert
  "Downstream/data/C3.cert" as C3_cert` with copies of `tests/golden/C3.*`. **PROVED**: `BC_2(C3) ≃+ ℤ^1 × Π ℤ/dᵢ`, `d = []`
  (A is 4×5), axioms as above.
* `run.sh` (clean downstream build + assertions), `closure.py` (static import closure, reuses `scripts/check_layers.py`), `README.md` (recipe, Spanish).

## The recipe that works (MEASURED)
`packagesDir = "../../.lake/packages"` in the downstream `lakefile.toml` (same trick as `docbuild/`). After `lake update` the manifest pins
exactly our revs (mathlib `56a0058…`; checked against the parent's checkout `git rev-parse HEAD`), nothing is cloned and Mathlib is not
rebuilt (the log has no `Built Mathlib…` line; `lake update` runs mathlib's post-update hook `cache get`, which reported "No files to download").
Mathlib has to come from the parent's already-built packages (or, for a real external user, from a normal `lake exe cache get`).
Without `packagesDir` Lake would put a second copy of Mathlib in `downstream/.lake/packages` (READ; not tried because it would download/compile ~7 GB).

## Measurements
| item | result |
|---|---|
| first `lake build` in downstream (SNFCert Core+Pres+BC compiled from scratch in the parent's `.lake/build`, then the 2 downstream files) | 77 s (9068 jobs, mostly Mathlib `.olean` replays) |
| `bash experiments/downstream/run.sh` (downstream `.lake/build` removed, parent's SNFCert oleans warm) | 38 s build, 39 s total; `Downstream.Snf` 29 s, `Downstream.BC` 21 s (parallel) |
| `.olean` of `SNFCert.*` produced in the parent `.lake/build` by the downstream build | 18, of which in Examples/Research/Scale/Audit: **0** |

Static import closure (`python3 experiments/downstream/closure.py`, SNFCert modules only; Mathlib not counted):
| import | modules | by layer |
|---|---|---|
| `SNFCert.Cert.Cmd` (= `Downstream/Snf`) | 10 | Core 10 |
| `SNFCert.Lib.GroupTab` | 7 | Core 5, BC 2 |
| `SNFCert.Lib.BCGeneric` | 12 | Core 6, Pres 1, BC 5 |
| `SNFCert.Lib.BCCert` (= `Downstream/BC`) | 18 | Core 11, Pres 1, BC 6 |
| `SNFCert` (aggregate) | 169 | Core 11, Pres 2, BC 18, Scale 15, Examples 97, Research 14, Audit 11, + root |

So the aggregate import is ~9× larger (in modules) than the BC use case and ~17× than `#snf_cert`; its build time was **not measured** (NOT DONE; CLAUDE.md says ≈2 min warm, 6 min cold for the whole project: READ).

## Findings for a real external user
1. **Works as designed**: a path dependency builds only the imported modules; the aggregate being the parent's only default target does not matter downstream. (`defaultTargets` of the *dependency* is ignored; the downstream's own `defaultTargets` rules.)
2. **`packagesDir` is required to avoid a second Mathlib** with a local path dependency; for a git dependency a normal Lake workflow applies (NOT DONE: no network test of `require … from git`). The downstream manifest is versioned and pins the same revs; if the parent bumps Mathlib the downstream manifest must be regenerated (`lake update`).
3. **Certificate paths are cwd-relative** (audit §4, confirmed). With `lake build` the cwd is the root of the project being built, also with `lake --dir experiments/downstream build` from `/tmp` (**MEASURED**, passes). But `lake env lean <abs path>/Downstream/Snf.lean` from another cwd fails: "cannot read the certificate file `Downstream/certs/mine.cert` (looked in the working directory and next to the Lean file)" — the second lookup is relative to `Downstream/`, so the path `Downstream/certs/…` is not found there (MEASURED). Recommendation for users: write the path relative to the project root and always build with `lake build`; or put certs next to the `.lean` file and use `"certs/mine.cert"`-style paths (the file-directory fallback; READ in `Cmd.lean`, not run). Not a bug; the error message is precise. A future improvement would be to also resolve relative to the Lake package root.
4. **Warning noise**: compiling the library as a dependency prints ~230 lines of linter warnings (`longLine` 100-char limit, deprecated `dif_pos` in `Core.lean`, "consider adding `module`" for the `import Mathlib` in `Core.lean`/`BC/Group.lean`) on the first build, most from `Cert/Cmd.lean` (71), `Cert/Target.lean` (29), `Lib/*` (63). Harmless but not what an external user should see. NOT FIXED (changing `leanOptions` or the sources would invalidate every module's trace for everyone; out of A4's scope). Suggested: `set_option linter.style.longLine false` in those files, or a `weak.linter.style.longLine = false` lakefile option, in a dedicated cleanup task.
5. `lake update` in the downstream triggers Mathlib's post-update hook (`lake exe cache get` in the mathlib directory) — harmless here ("No files to download"), but it needs network in a fresh setup.
6. The git worktree used for this task had no `.lake`; `.lake/packages` was symlinked to the main checkout's (build artefact, not committed).

## Library changes
None (no packaging fix was needed). Protected statements untouched.

## CI
`scripts/ci.sh` gets one gate `downstream project` (`bash experiments/downstream/run.sh`, ≈40 s warm, skippable with `CI_SKIP_DOWNSTREAM=1`). It relies on `../../.lake/packages` existing, which is true after the gate `lake build` (the GitHub workflow runs `ci.sh` from a repo checkout with `lake exe cache get`; READ, workflow not run).

## NOT DONE
git-URL `require`; second-Mathlib baseline; build time of the aggregate; Windows/Linux runs; docs-site (doc-gen4) for downstream.

## CI run (after merging master d2d3ba4+)
`bash scripts/ci.sh`: PASS lake build (615s, cold worktree), forbidden tokens, axioms gate, python suites, layer check, **downstream project (7 s when the parent is already built; 38 s in the earlier isolated run)** — CI: ALL GATES PASSED (MEASURED).
