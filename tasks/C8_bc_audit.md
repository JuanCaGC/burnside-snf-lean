# Task C8 — independent audit of the Lean definition of `BC_n(G)` (red team, third implementation)

Read first: `CLAUDE.md`, `docs/spec/bc_definition.md` (the specification), `docs/reports/C2_bc_model.md`,
`docs/reports/C5_audit.md` (the previous audit, for style), `SNFCert/BC/*.lean`, `SNFCert/Presentation.lean`.
You did not write this code. **Do not read the Julia `bc_direct` source and do not read the Lean model before you have
written your own implementation** (steps 1–2): independence is the point.

## Goal
Decide whether `BCModel n G` is the group the specification (and the paper's §4 definition as summarised there) describes,
by building a third, independent implementation and attacking the model with targeted tests. The student has to defend
the `REVIEW:` definitions orally; give them evidence and a list of exact places to read.

## Steps
1. **Independent implementation in Python** (`scripts/audit_bc_py.py`, standard library only): from the mathematical definition in the
   spec §1 alone, enumerate symbols and relations (C) for **all** `g`, (V), (B2) with `Θ₂`, for `C₃, C₄, S₃, D₅ (order 10), S₄,
   C₂×S₃` (as permutation groups; characters as value tables mod the exponent). Compute the symbol sets and the cokernel
   (use `scripts/snf_py.py` or your own elimination). Compare with the spec table and with `certs/oracle/*.txt`.
2. Compare with the Lean model's output (`SNFCert/BC/Dump.lean`, `scripts/run_symbol_tests.sh`): symbol sets, and the **row lattices**
   (compare Hermite normal forms of the relation matrices after matching symbols), not only the cokernels.
3. **Sensitivity (each relation must matter).** Using your Python code, drop one ingredient at a time and record how the cokernel changes:
   no (C); no (V); no (4.1); (B2) without `Θ₂` (this is `BC′_n`, Theorem 5.2's intermediate object); (C) only for generators.
   Each omission that does *not* change any group is a weak test and must be reported.
4. **Targeted attacks on the Lean model** (write them as scripts or `example`s, never edit definitions):
   (a) permute the `GroupEnum` list order (`S₃`, `C₂×S₃`) and recompute: same cokernel and same row lattice up to relabelling?
   (b) `colOf` out-of-range: find any case (`n = 3`, other groups) where a symbol lookup falls outside; (c) the (B2) side condition
   "some `b_k ∈ ⟨δ⟩`" versus "`β|_{ker δ}` has a zero entry" on `S₄`, `C₂×S₃`, `D₅` (C2 checked only `S₃`); (d) subgroup enumeration completeness
   against an independent count (number of subgroups and abelian subgroups of each group: S₃ 6/5, S₄ 30/..., compute by brute force);
   (e) characters: `#H^∨ = |H|` for every abelian `H`; (f) the exponent `D`; (g) the `C₂×S₃` labelling claim.
5. Read the 8 deviations in the C2 report and say, for each, whether you agree it is harmless; for each `REVIEW:` docstring say whether the code
   does what the docstring says (cite file:line).
6. Report `docs/reports/C8_bc_audit.md`: verdict, findings ranked by severity with file:line and suggested fixes, the sensitivity table,
   and "what a reader must still check against the paper by hand" (things no program can decide).

## Acceptance
The report quotes every command; `scripts/audit_bc_py.py` is runnable; no definition or statement was changed (you may add tests/scripts and
one import line). Any disagreement between your implementation and Lean/Julia is a finding: investigate it to the root cause, do not average it away.

## Stop
≈ 3 h wall-clock.
