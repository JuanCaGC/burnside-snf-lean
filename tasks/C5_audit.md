# Task C5 — independent audit of the Lean development (red team; read-mostly)

Read first: `CLAUDE.md`, `NOTES.md`, all of `SNFCert/*.lean` (not `Spike/`, `Toy.lean`), `scripts/export_snf.py`.
You did not write this code. Assume it contains mistakes and look for them.

## Goal
Decide whether the claims in `NOTES.md` and in the docstrings are true, whether the statements mean what they say,
and produce the complete list of what a reader must trust. The student will use your report in the write-up
("what is trusted, what is proved, what is not checked") and must be able to defend it orally.

## Checks (do all; report each as OK / issue / not checked)
1. **Statement faithfulness.** For Theorems 1 and 2, `Certificate.check/sound`, `S3_group`, `S4_group`, `C2S3_group`:
   write the statement in plain mathematics, then argue (or find a counterexample) that the Lean text says exactly
   that. Pay attention to: rows vs columns (`Coker A = ℤⁿ/rowspan A`, Julia uses `coker(Aᵀ)`), `diagEntry`
   padding for `n > m`, `IsDiagRect` for rectangular `D`, `ZMod 0 = ℤ`, `freeRank`/`torsionInvariants` definitions
   via `List.finRange … filter`, dropping `|d| = 1`, signs of `d`.
2. **Vacuity.** Are the hypotheses satisfiable beyond the concrete data (e.g. edge cases `m = 0`, `n = 0`,
   `m < n`, `m > n`, zero matrix)? Instantiate the general theorems on tiny cases by hand or with `example`.
3. **Glue.** `toMat` / `WF` / `toMat_apply`: can well-formed-looking data be misread (padding by `getD`,
   out-of-range entries silently `0`)? Is shape consistency between `Data/*.lean` and the literals `10 7`, `54 32`,
   `59 42` actually checked in Lean (`*_wf` theorems) for all of A, U, V, D, Uinv, Vinv?
4. **Exporter.** Can `scripts/export_snf.py` silently drop, reorder or transpose data? Compare each
   `SNFCert/Data/*.lean` against `certs/*.txt` / the original Julia files with an independent re-parse.
5. **Mutation tests (permanent).** Create `SNFCert/NegativeTests.lean`: for S₃ (small) corrupt one entry of each of
   `A, U, V, D, Uinv, Vinv` in turn (copy the data into the test file with a patch) and prove by `decide +kernel` that
   `check = false`; also corrupt the diagonal so that `IsDiagRect` fails. Add the file to the root imports.
6. **Trust base.** `#print axioms` for every final theorem; confirm no `native_decide`, `sorry`, `axiom`, `unsafe`,
   `implemented_by`, `@[extern]`, `partial` in `SNFCert/` (grep, quote the command). Explain precisely what
   `decide +kernel` trusts (kernel only) versus `decide` and `native_decide`.
7. **Docs vs reality.** List every sentence in `NOTES.md` and docstrings that is wrong, stale or over-claiming
   (e.g. timings, "all Lean files are imported by the root").
8. **What is not proved.** The list the write-up needs: (a) that `A` is the relation matrix of `BC_n(G)` (Theorem 5.2
   of arXiv:2112.12801), (b) that Theorem 5.2 matches the direct definition, (c) correctness of Julia/GAP/OSCAR
   (irrelevant to soundness but relevant to meaning), (d) the exporter, (e) `toMat`.

## Deliverables
`docs/reports/C5_audit.md` (findings ranked by severity, each with file:line and a suggested fix),
`SNFCert/NegativeTests.lean`, optionally small fixes **only** for typos in docs/comments (never statements).

## Acceptance criteria
`lake build` green with your tests included; the report quotes the commands used; no statement was changed.

## Stop conditions
≈ 2 h wall-clock.
