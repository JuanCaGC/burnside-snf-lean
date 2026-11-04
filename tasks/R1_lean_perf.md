# Task R1 — Lean side: where do time and memory go, and what can safely be made faster?

Read first: `CLAUDE.md`, `tasks/R0_common.md`, `docs/reports/C1_fast_checker.md`, `docs/reports/C7_bc_step_e.md` (measurements table), `docs/reports/C5_audit.md` §6.

## Goal
A measured map of the build cost of this repository and a ranked list of optimisations, with the safe ones implemented.

## Steps
1. **Profile the whole build, one module at a time** (`python3 scripts/memtime.py` exists; wall time and peak RSS per module, from a warm Mathlib cache):
   table of the 20 most expensive modules. State the total `lake build` time and which modules must not run in parallel.
2. **Legacy dense instances** (`SNFCert/Instances.lean` ≈ 158 s / 11 GB, `InstancesC2S3.lean` ≈ 251 s / 12 GB): the sparse checker of C1 proves the
   same groups in under a second. Design (and implement if it works) a replacement that keeps the *statements* `S3_group`, `S4_group`, `C2S3_group`,
   `S3_check`, `S4_check`, `C2S3_check` identical in meaning but proves them from the sparse results plus a cheap proof that the dense data equals the sparse
   data (`toMat` of both). Measure before/after build time and peak memory. If a statement's exact text must change, stop and report instead.
3. **Elaboration cost of generated data**: the dense exporter still emits `-1` literals (C1 found ≈ 0.1 s of typeclass search each). Measure
   `set_option profiler true` on the dense data modules and apply the `Int.ofNat` / `Int.negSucc` emission to `scripts/export_snf.py` if it pays off
   (regenerate, check the theorems still build).
4. **BC model stages** (`SNFCert/BC/Stage/S4.lean`: 350 s / 8.2 GB; `BC2S4`; `Stage/C2xS3`): profile with `set_option profiler true`,
   find the dominant theorems, and evaluate (do not necessarily implement) the options listed in C7's "Not tried": packed multiplication table,
   splitting the stage into several files, a faster `dropTrivialRows` (it uses `acc.contains`, quadratic), different list representations.
   Only implement a change if (a) the output of every model function is unchanged — re-run `scripts/run_symbol_tests.sh` and `scripts/check_cokernels.sh` — or (b) you prove
   the new function equals the old one. Never touch the meaning of `REVIEW:` definitions.
5. **Scaling question**: extrapolate from your measurements what limits `BC_2(S_5)` / `BC_2(A_5)` (60 elements) *from the definition* in the kernel
   (symbols count, relation count, which stage blows up) and what would be needed (algorithmic, not hardware).
6. **Build ergonomics**: can the heavy modules be split or marked so that a default `lake build` fits in 8 GB? Propose and test.

## Deliverables
`docs/reports/R1_lean_perf.md` (tables with commands; ranked optimisation list with measured or estimated gain and risk; what you implemented and the
before/after numbers) + a branch with the implemented safe changes, `lake build` green, axioms audit unchanged.

## Time-box
≈ 4 h.
