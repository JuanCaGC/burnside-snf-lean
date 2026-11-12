import SNFCert.Roadmap.Thm52Cross
import SNFCert.BC.BC2A5
import SNFCert.Lib.BCCert

/-!
# More cross-corollaries (task B7-cross): Julia's Theorem-5.2 matrix vs. the direct-definition model

Extends `SNFCert/Roadmap/Thm52Cross.lean` (S₃, S₄, C₂×S₃) to `A₅` and to the dihedral groups
`D₅`, `D₇` (task B7-cross).  Nothing new is computed for `A₅`: the
statement joins `A5_sparse_group` (the sparse certificate of Julia's 45×26 matrix) and `BC2_A5`
(the model `BCModel 2 a5E`, 2939×209 relation matrix computed inside Lean).
-/

set_option linter.style.longLine false

open SNFCert SNFCert.Sparse SNFCert.BC SNFCert.Lib

namespace SNFCert.Roadmap

/-- `REVIEW:` **`BC₂(A₅)`, Julia vs. the definition.**  The group presented by the 45×26 matrix of
Julia's Theorem-5.2 construction (`Data.Sparse.A5.A`, certified by the sparse checker:
`Coker ≃ (ℤ/2)³`) is abstractly isomorphic to `BCModel 2 a5E`, the group built from the direct
definition of the paper for `alternatingGroup (Fin 5)` (certified by the staged R9 computation:
`≃ (ℤ/2)³`).

What this claims: two groups, obtained by two *different* computations on two *different* matrices
(45×26 vs. 2939×209), are isomorphic as abstract groups.  What it does NOT claim: that the isomorphism
is induced by the paper's `Ψ`/`Φ` (it is the composite through the common target `(ℤ/2)³`), nor
anything about other `G`, `n`; it is not a proof of Theorem 5.2.  Same shape as
`thm52_S3_iso_BCModel` etc. in `Thm52Cross.lean`. -/
theorem thm52_A5_iso_BCModel :
    Nonempty (Coker (SparseMat.toMat 45 26 Data.Sparse.A5.A) ≃+ BCModel 2 a5E) := by
  obtain ⟨e1⟩ := A5_sparse_group
  obtain ⟨e2⟩ := BC2_A5
  exact ⟨e1.trans (A5cert.groupEquiv.trans e2.symm)⟩

end SNFCert.Roadmap

/-! ## `D₅` and `D₇`: the model side through `#bc_cert`

These dihedral instances use a table group rather than a Mathlib `DihedralGroup` enumeration: the Cayley table is
`data/crossmore/D<p>.group` (written by `scripts/gen_dihedral_group.py`, untrusted; the kernel decides the
group axioms of the table), and the SNF certificate of the model's relation matrix
`data/crossmore/D<p>.cert` was produced by `scripts/snf_py.py` (untrusted; `#bc_cert` makes the kernel check that
its `A` *is* the matrix `BCModel` computes and that `U A V = D`).  The theorem of the command is
`BC_2(D_p) ≃+ ℤ^0 × Π ℤ/dᵢ`; the cross statements then compose it with the sparse certificate of
Julia's Theorem-5.2 matrix (`D5_sparse_group`, `D7_sparse_group`). -/

#bc_cert group "data/crossmore/D5.group" n 2 cert "data/crossmore/D5.cert" as BC2_D5_model
#bc_cert group "data/crossmore/D7.group" n 2 cert "data/crossmore/D7.cert" as BC2_D7_model

#print axioms BC2_D5_model
#print axioms BC2_D7_model

namespace SNFCert.Roadmap

/-- `(Fin 0 → ℤ) × M ≃+ M`: no free part. -/
def noFreePart (M : Type) [AddCommGroup M] : (Fin 0 → ℤ) × M ≃+ M :=
  AddEquiv.uniqueProd

/-- `REVIEW:` **`BC₂(D₅)`, Julia vs. the definition.**  The group presented by the 26×16 matrix of Julia's
Theorem-5.2 construction (`Data.Sparse.D5.A`, sparse certificate: `Coker ≃ (ℤ/2)²`) is abstractly isomorphic
to `BCModel 2 (enum D5table)`, the group the direct definition gives for the dihedral group of order 10
given by the Cayley table `data/crossmore/D5.group` (certificate of the 74×24 model matrix: `≃ (ℤ/2)²`).

Claimed: two groups obtained by two different computations on two different matrices (26×16 vs. 74×24)
are isomorphic as abstract groups.  NOT claimed: that the isomorphism is the paper's `Ψ`/`Φ` (it is the composite
through the common target `(ℤ/2)²`); that the table is the dihedral group the reader has in mind (the table is read
from a file; the kernel only checks that it is a group, not which one; order 10 and the size of the symbols/rows
match `D₅`, the permutation section of the file is not part of the statement); that Julia's group enumeration is
the same as the file's (not needed: the statement is about abstract groups); anything for other `G` or `n`. -/
theorem thm52_D5_iso_BCModel :
    Nonempty (Coker (SparseMat.toMat 26 16 Data.Sparse.D5.A) ≃+
      BCModel 2 (FinGroupTable.enum BC2_D5_model.table BC2_D5_model.isGroup)) := by
  obtain ⟨e1⟩ := D5_sparse_group
  obtain ⟨e2⟩ := BC2_D5_model
  exact ⟨e1.trans ((AddEquiv.refl _).trans ((noFreePart _).symm.trans e2.symm))⟩

/-- `REVIEW:` **`BC₂(D₇)`, Julia vs. the definition.**  As `thm52_D5_iso_BCModel` for the dihedral group of
order 14 (`data/crossmore/D7.group`): Julia's 50×29 Theorem-5.2 matrix (`Coker ≃ (ℤ/2)² × ℤ/4`) versus the
146×41 matrix of `BCModel 2 (enum D7table)` (`≃ (ℤ/2)² × ℤ/4`).  Same claims and same non-claims. -/
theorem thm52_D7_iso_BCModel :
    Nonempty (Coker (SparseMat.toMat 50 29 Data.Sparse.D7.A) ≃+
      BCModel 2 (FinGroupTable.enum BC2_D7_model.table BC2_D7_model.isGroup)) := by
  obtain ⟨e1⟩ := D7_sparse_group
  obtain ⟨e2⟩ := BC2_D7_model
  exact ⟨e1.trans ((AddEquiv.refl _).trans ((noFreePart _).symm.trans e2.symm))⟩

end SNFCert.Roadmap

#print axioms SNFCert.Roadmap.thm52_A5_iso_BCModel
#print axioms SNFCert.Roadmap.thm52_D5_iso_BCModel
#print axioms SNFCert.Roadmap.thm52_D7_iso_BCModel
