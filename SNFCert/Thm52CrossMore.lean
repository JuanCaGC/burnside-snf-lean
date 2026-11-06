import SNFCert.Roadmap.Thm52Cross
import SNFCert.BC.BC2A5

/-!
# More cross-corollaries (task B7-cross): Julia's Theorem-5.2 matrix vs. the direct-definition model

Extends `SNFCert/Roadmap/Thm52Cross.lean` (S₃, S₄, C₂×S₃) to `A₅` (and, in the same module, to the
dihedral groups `D₅`, `D₇` when they are added below).  Nothing new is computed for `A₅`: the
statement joins `A5_sparse_group` (the sparse certificate of Julia's 45×26 matrix) and `BC2_A5`
(the model `BCModel 2 a5E`, 2939×209 relation matrix computed inside Lean).
-/

open SNFCert SNFCert.Sparse SNFCert.BC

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

#print axioms SNFCert.Roadmap.thm52_A5_iso_BCModel
