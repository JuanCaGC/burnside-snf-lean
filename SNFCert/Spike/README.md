# SNFCert/Spike/ — Phase-0 experiments (historical, not imported)

These are the first experiments of the project (list-based and matrix-based checkers on `S₃` and `S₄`, timing variants with `decide`, `rfl` and `native_decide`).
**No module here is imported by `SNFCert.lean`**, so none of it is part of what `lake build` of the library proves.

`Experiments/TestListsS4native.lean` uses `native_decide` deliberately, to compare it with `decide +kernel`; that is the reason the CI token gate (gate 2) excludes this directory.
The conclusion of these experiments (use `decide +kernel`, a list-based or sparse checker, integer inverses instead of determinants) is what the library under `SNFCert/` implements;
the numbers are in `NOTES.md` ("Phase 0 results", "Timings"). See [`REVIEWING.md`](../../REVIEWING.md).
