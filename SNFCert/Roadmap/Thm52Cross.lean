import SNFCert.SparseInstances
import SNFCert.BC.BC2S3
import SNFCert.BC.BC2S4
import SNFCert.BC.BC2C2S3

/-!
# Cross-corollary (task R4, step 1): Julia's Theorem-5.2 matrix and the direct definition give isomorphic groups

For `G ∈ {S₃, S₄, C₂×S₃}` the repository proves, by the Lean kernel, two separate facts about two
*different* integer matrices:

* (i)  the group presented by the **Theorem 5.2 matrix** produced by Julia
  (`Data.Sparse.*.A`, sizes 10×7, 54×32, 59×42) is an explicit finite abelian group
  (`SNFCert.Sparse.S3_sparse_group`, `S4_sparse_group`, `C2xS3_sparse_group`);
* (ii) the group `BCModel 2 E` defined **from the direct definition of the paper** (§4, relations
  (C), (V), (B2) computed inside Lean) is the *same* explicit group
  (`BC2_S3`, `BC2_S4`, `BC2_C2S3`).

Composing, the two presented groups are abstractly isomorphic.

**What this says.**  `Coker A_{5.2} ≃+ BCModel 2 E`: the two finitely presented abelian groups are
isomorphic as abstract groups, for these three `G`.  **What it does NOT say.**  It does not say that
the isomorphism is induced by the paper's map `Ψ` (or `Φ`) between the two presentations, nor that
the presentations are related for any other `G` or `n`; it does not prove Theorem 5.2.  It is the
consequence, for three groups, of two computations that happen to land on the same answer.
Everything below is a term built from existing theorems: nothing new is computed here.
-/

open SNFCert SNFCert.Sparse SNFCert.BC

namespace SNFCert.Roadmap

/-- `Π i : Fin [2].length, ZMod ([2].get i) ≃+ ZMod 2`. -/
def s3GroupEquiv : (Π i : Fin ([2]).length, ZMod (([2]).get i)) ≃+ ZMod 2 := by
  let _ : Unique (Fin [2].length) := inferInstanceAs (Unique (Fin 1))
  exact (AddEquiv.piUnique (fun i : Fin [2].length => ZMod ([2].get i))).trans
    (ZMod.ringEquivCongr (by rfl)).toAddEquiv

/-- **`BC₂(S₃)`:** the group presented by the 10×7 Theorem-5.2 matrix of Julia is isomorphic to
`BCModel 2 s3E`, the group defined from the direct definition. -/
theorem thm52_S3_iso_BCModel :
    Nonempty (Coker (SparseMat.toMat 10 7 Data.Sparse.S3.A) ≃+ BCModel 2 s3E) := by
  obtain ⟨e1⟩ := S3_sparse_group
  obtain ⟨e2⟩ := BC2_S3
  exact ⟨e1.trans (s3GroupEquiv.trans e2.symm)⟩

/-- **`BC₂(S₄)`:** the 54×32 Theorem-5.2 matrix vs. `BCModel 2 s4E`. -/
theorem thm52_S4_iso_BCModel :
    Nonempty (Coker (SparseMat.toMat 54 32 Data.Sparse.S4.A) ≃+ BCModel 2 s4E) := by
  obtain ⟨e1⟩ := S4_sparse_group
  obtain ⟨e2⟩ := BC2_S4
  exact ⟨e1.trans (S4cert.groupEquiv.trans e2.symm)⟩

/-- **`BC₂(C₂×S₃)`:** the 59×42 Theorem-5.2 matrix vs. `BCModel 2 c2s3E`. -/
theorem thm52_C2S3_iso_BCModel :
    Nonempty (Coker (SparseMat.toMat 59 42 Data.Sparse.C2xS3.A) ≃+ BCModel 2 c2s3E) := by
  obtain ⟨e1⟩ := C2xS3_sparse_group
  obtain ⟨e2⟩ := BC2_C2S3
  exact ⟨e1.trans (C2S3cert.groupEquiv.trans e2.symm)⟩

end SNFCert.Roadmap

#print axioms SNFCert.Roadmap.thm52_S3_iso_BCModel
#print axioms SNFCert.Roadmap.thm52_S4_iso_BCModel
#print axioms SNFCert.Roadmap.thm52_C2S3_iso_BCModel
