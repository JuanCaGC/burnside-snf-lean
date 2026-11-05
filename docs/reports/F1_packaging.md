# F1 — packaging the repository as a Lean library

Branch `claude/f1-packaging-8a2de8`. Written by Claude (AI-assisted). Scope: `docs/design/library.md` §4, §9 (F1) and `docs/design/decisions.md`.
**No existing `.lean` file was moved, renamed or edited; `SNFCert.lean` is byte-identical; no statement changed; `lake-manifest.json` unchanged (no new dependency).**
Labels: MEASURED = a command I ran in this session.

## Summary (10 lines)
1. `lakefile.toml` now defines 7 split libraries by module lists (`SNFCertCore`, `Pres`, `BC`, `Scale`, `Examples`, `Research`, `Audit`) plus the unchanged aggregate `SNFCert` (still the only `defaultTargets`). Every `.lean` module is in exactly one split lib (enforced by `scripts/check_layers.py`).
2. MEASURED job counts: `lake build` **9127 before (full baseline run, 629 s wall under load from R9) → 9127 after**. `lake build SNFCertCore` 9053 jobs, `SNFCertPres` 9052, `SNFCertBC` 9066, `SNFCertScale` 9100, `SNFCertExamples` 9090, `SNFCertAudit` 9115 (the ≈9031 baseline are Mathlib jobs).
3. `SNFCertCore` compiles only `Core, Torsion, Checker, Sparse/{Defs,Soundness,Bridge}` and their Mathlib imports; its import closure (computed from the `import` lines) contains no `Data/*` or `Stage/*` module (the 74 extra jobs of the aggregate over Core are the rest of the project).
4. `scripts/check_layers.py` (reads the libs from `lakefile.toml`, imports from the sources): **6 import-direction violations, all `Roadmap` (Scale) → Examples** (`PsiS3` → `BC.BC2S3`, `Data.Sparse.S3`; `Thm52Cross` → `BC.BC2S3/BC2C2S3/BC2S4`, `SparseInstances`). Not fixed (would need Lean edits); listed in `scripts/layers_known.txt`; CI fails on any new one or `--strict`.
5. `README.md` rewritten for outsiders (what/proved/trusted, `require` snippet with placeholder URL and Mathlib `v4.35.0`, a 10-line quick start that I compiled, layout, links); `TODO(student): license`, no `LICENSE`.
6. `TRUST.md` added (trusted base, statements incl. `BCModel`/`REVIEW:`, untrusted producers, six open gaps), every claim with a file pointer taken from `trust_map.md`, `C8`, `C9`, `C10`, `R4`, `R7` reports.
7. `scripts/ci.sh` + `ci/github-actions-ci.yml` (template; cannot be pushed under `.github/workflows` with this token) run: `lake build`, forbidden-token grep, axioms gate (`scripts/axioms_gate.py` over `SNFCert/Axioms.lean`, new `ci/AxiomsExtra.lean`, and the `#print axioms` lines of the build log), Python suites, layer check. All pass (output below). The gate was checked to fail on `sorryAx`/`ofReduceBool` and on an empty input; the grep was checked to catch a planted `sorry`.
8. `docs/guide/library/README.md`: lib ↔ guide map, layering, building a part, CI, doc-gen4 note; `docbuild/lakefile.toml` is an unrun template (separate Lake project, root manifest untouched).
9. Lake finding: `A.*` globs made Lake try to build a non-existent `SNFCert.Data` (`error: no such file ... SNFCert/Data.lean`); use `A.+` for directories without an `A.lean` (noted in the lakefile).
10. Not verified: see the last section.

## Libraries (modules per lib, from `check_layers.py`)
Audit 5 · BC 14 · Core 6 · Examples 28 · Pres 2 · Research 31 · Scale 12 (98 modules, excluding the root).
Deviations from the brief, deliberate: (a) an extra `SNFCertAudit` lib for `Axioms`, `NegativeTests*`, `BC/AuditC8*` (they import everything, so they cannot sit in a lower layer); (b) `BC/Dump` in Research, `BC/StageGen` and the framework `BC/Stage` in BC, generated `BC/Stage/**` in Examples; (c) `defaultTargets` stays `["SNFCert"]` (library.md suggested Core+BC, but the brief requires `lake build` to remain the same 9127 jobs).

## Import-direction check
Allowed table is in the docstring of `scripts/check_layers.py`. Output (MEASURED): `import violations: 6 (6 known, 0 new)`, listed above. Consequence for users: a downstream package that needs `SNFCertScale` also gets the Examples data. Fix options for a later phase: move `Thm52Cross`/`PsiS3` to Examples, or lower their inputs.

## Output of `bash scripts/ci.sh` (MEASURED, warm tree)
```
 ================
PASS  lake build (3s)
PASS  forbidden tokens (0s)
PASS  axioms gate (8s)
PASS  python suites (16s)
PASS  layer check (0s)
CI: ALL GATES PASSED
```
(The "lake build" line is 3 s because the tree was already built; the full cold build is ≈ 6 min.) Axioms gate: 110 declarations audited, 104 with exactly `propext, Classical.choice, Quot.sound`, 6 with a subset (e.g. `[propext]`).

## What I did not verify
* `lake build SNFCertResearch` as a whole: it includes `Spike/Experiments/*` (heavy, deliberately never built by default) and the non-imported `Modular/Data/P2R3N3L2`; I started it by mistake, saw it spawn those, and stopped it. Verified instead `lake build SNFCert.Modular.All SNFCert.Toy` (9062 jobs). So `SNFCertResearch` is *not* a cheap target.
* A cold (empty `.lake/build`) build with the new lakefile; only a warm one. I did not check that a *downstream* project can `require` the package (no git URL yet).
* Whether Lake treats the intentionally overlapping libs identically on other Lake versions (worked on the pinned toolchain).
* doc-gen4: nothing run; the `doc-gen4` tag name is a guess.
* `.github/workflows` YAML was not executed anywhere.
* `TRUST.md` pointers are line numbers of this tree; I re-checked the ones I quoted from `grep`, and took the rest from `trust_map.md` (written on an earlier branch).
