# Report C7 — `BC₂(C₂×S₃)` and `BC₂(S₄)` proved in Lean from the definition

Branch `claude/youthful-cerf-w46wwh` (written by Claude, AI-assisted; to be reviewed by the student).
Starting point: master after C1 (sparse checker) and C2 (`BCModel`, `BC2_S3`). Task brief: `tasks/C7_bc_step_e.md`.

## Status
(filled in at the end — see "Log" for the running record)

## Log
- Step 0 `bash scripts/cloud_bootstrap.sh`: OK. Note: this machine has no `/usr/bin/time`; I added `scripts/memtime.py`
  (wall time + peak RSS of a process tree). The Mathlib import alone shows ≈ 6.4–7.0 GB peak RSS (mostly memory-mapped
  `.olean` files), so *memory figures below are "peak RSS" including that baseline*.
- Baseline (before any change): kernel evaluation of `s4E.tab.subgroups.length = 30` ⇒ **158 s, 12.4 GB**;
  `c2s3E.tab.subgroups.length` ⇒ 22 s, 7.8 GB. (C2's "killed at ≈ 8 GB" does not apply to this container: it has 15 GB, the
  12.4 GB job survived. On a smaller machine it would not.)
- Stage 1 (C₂×S₃): `SNFCert/BC/Stage.lean` (generic lemmas), `SNFCert/BC/StageGen.lean` (generator), generated
  `SNFCert/BC/Stage/C2xS3.lean`: whole file checks in 49 s (≈ 0.3 GB above baseline). Commit `2a136f7`.
- Stage 2 (C₂×S₃ certificate): `scripts/regen_bc_sparse.sh C2xS3 2 BCModelC2xS3`, `SNFCert/BC/BC2C2S3.lean`:
  **`BC2_C2S3` proved**, axioms `propext, Classical.choice, Quot.sound`. Commit `dfa1ac1`.
