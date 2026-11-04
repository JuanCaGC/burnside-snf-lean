# Report C2 — `BC_n(G)` defined inside Lean

Branch: `claude/zealous-davinci-aelvcs`. Running log (newest last). Honest status at the end of the file.

## Log
- **Step 0** `bash scripts/cloud_bootstrap.sh` OK (≈3 min: elan, `lake exe cache get`, smoke build). No network problems.
- **Step A** `SNFCert/Presentation.lean`: `SparseRow`, `relMatrix`, `PresentedGroup`, `relMatrix_eq_toMat`,
  `PresentedGroup.equiv_of_check` (bridge to `Certificate.sound`). Builds, no sorry.
- **Step B** `SNFCert/BC/{Group,Char,Model}.lean`: `GroupEnum` (list of all elements of the Mathlib group,
  `tab_spec` proves the extracted table is the group multiplication), subgroups (cyclic closure + joins to a fixpoint),
  characters as value lists mod `D`, symbols, relations (C) for all `g`, (V), (B2) with `Θ₂`, `BCModel`.
- **Step C** `scripts/run_symbol_tests.sh` + `scripts/compare_symbols.py`: symbol *sets* (as multisets of lines) of
  S₃ n=2 (11), S₃ n=3 (18), C₃ n=2 (5) are **equal** to `certs/oracle`. Kernel tests in `SNFCert/BC/Tests.lean`
  (group table, `#subgroups`, `#chars = |H|`, symbol counts, Θ₂ equivalence, rows in range).
- **Step D** `scripts/snf_py.py` (own sparse SNF with U,Uinv,V,Vinv; reproduces the `D` of all six `certs/*.txt`
  incl. S₆ 591×259), `scripts/regen_bc_data.sh`, `SNFCert/Data/BCModelS3.lean`, `SNFCert/BC/BC2S3.lean`:
  `theorem BC2_S3 : Nonempty (BCModel 2 s3E ≃+ ZMod 2)`; axioms `propext, Classical.choice, Quot.sound`.
