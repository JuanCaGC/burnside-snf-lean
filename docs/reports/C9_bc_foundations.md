# Report C9 — foundations of the BC model (what is now a theorem instead of code to read)

Branch `claude/wizardly-cray-hfhrlr`. Written by Claude (AI-assisted; everything is to be reviewed by the student).
No existing `REVIEW:` definition was changed. New files import only `SNFCert.Presentation` and `SNFCert.BC.{Group,Char,Model}`.

## Status
| target | status |
|---|---|
| T1 cleaning preserves the relation lattice | **done** |
| T2 declarative relations | in progress |
| T3 (B2) side condition | not started |
| T4 order independence | not started |

## T1 — `dropTrivialRows` does not change the lattice (done)
Files: `SNFCert/PresentedLattice.lean` (imports `SNFCert.Presentation` only), `SNFCert/BC/Clean.lean`.

* `rowLattice n rows : Submodule ℤ (Fin n → ℤ)` := span of the coefficient vectors of the rows (depends on the *set* of rows only).
* `rowSpan_relMatrix : rowSpan (relMatrix rows.length n rows) = rowLattice n rows`.
* `SparseRow.coeff_normalize : r.normalize.coeff j = r.coeff j`.
* `mem_dropTrivialRows : x ∈ dropTrivialRows rows ↔ ∃ r ∈ rows, x = r.normalize ∧ r.normalize ≠ []`.
* **`rowLattice_dropTrivialRows : rowLattice n (dropTrivialRows rows) = rowLattice n rows`** for *any* `rows`.
* `PresentedGroup.equivDropTrivialRows : PresentedGroup (dropTrivialRows rows).length n (dropTrivialRows rows) ≃+ PresentedGroup rows.length n rows`.
* `GTab.rawRows T n := syms.flatMap (relC ++ relV ++ relB2)`, `relationRows_eq_dropTrivialRows : relationRows = dropTrivialRows rawRows` (`rfl`),
  and **`BCModel.equivRaw n E : BCModel n E ≃+ PresentedGroup rawRows.length #symbols rawRows`**.

Consequence: the normalisation, the removal of zero rows and of repeated rows (C2 deviation 3) are not part of the mathematical definition.
Axioms: `propext, Classical.choice, Quot.sound`.
