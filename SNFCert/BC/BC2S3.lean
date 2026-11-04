import SNFCert.BC.Tests
import SNFCert.Data.BCModelS3

/-!
# `BC₂(S₃) ≃ ℤ/2`, from the definition (task C2, Step D)

Pipeline: `s3E : GroupEnum (Equiv.Perm (Fin 3))` → *Lean* computes `relationRows` (the relations
(C), (V), (B2) of the model) → `scripts/snf_py.py` (untrusted) produced `SNFCert/Data/BCModelS3.lean`
(`A`, `U`, `V`, `D`, `Uinv`, `Vinv`) from the matrix printed by `Dump.lean` → the kernel checks
`denseRows 11 relationRows = Data.A` (the data matrix **is** the relation matrix computed by the
model), `U A V = D`, `U U⁻¹ = 1`, `V V⁻¹ = 1`, `D` diagonal.
-/

open Matrix SNFCert

namespace SNFCert.BC

/-- The relation rows of the model of `BC₂(S₃)`. -/
abbrev S3rows : List SparseRow := s3E.tab.relationRows 2

theorem S3_shape : S3rows.length = 26 ∧ (s3E.tab.symbols 2).length = 11 := by decide +kernel

/-- **The exported matrix is the relation matrix computed by the model.** -/
theorem S3_rows_dense : denseRows 11 S3rows = Data.BCModelS3.A := by decide +kernel

def S3bcCert : Certificate 26 11 where
  A := toMat 26 11 Data.BCModelS3.A
  U := toMat 26 26 Data.BCModelS3.U
  V := toMat 11 11 Data.BCModelS3.V
  D := toMat 26 11 Data.BCModelS3.D
  Uinv := toMat 26 26 Data.BCModelS3.Uinv
  Vinv := toMat 11 11 Data.BCModelS3.Vinv

theorem S3bc_UAV : S3bcCert.U * S3bcCert.A * S3bcCert.V = S3bcCert.D := by decide +kernel
theorem S3bc_UUinv : S3bcCert.U * S3bcCert.Uinv = 1 := by decide +kernel
theorem S3bc_VVinv : S3bcCert.V * S3bcCert.Vinv = 1 := by decide +kernel
theorem S3bc_diag : IsDiagRect S3bcCert.D := by decide +kernel

theorem S3bc_check : S3bcCert.check = true := by
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨S3bc_UAV, S3bc_UUinv⟩, S3bc_VVinv⟩, S3bc_diag⟩

theorem S3bc_invariants :
    freeRank (diagEntry (toMat 26 11 Data.BCModelS3.D)) = 0 ∧
      torsionInvariants (diagEntry (toMat 26 11 Data.BCModelS3.D)) = [2] := by decide +kernel

theorem S3bc_A : S3bcCert.A = relMatrix 26 11 S3rows := by
  rw [relMatrix_eq_toMat, S3_rows_dense]; rfl

/-- **`BC₂(S₃) ≅ ℤ/2`**, where `BC₂(S₃)` is the group `BCModel 2 s3E` defined from the definition of
Tschinkel–Yang–Zhang for the Mathlib group `Equiv.Perm (Fin 3)`. -/
theorem BC2_S3 : Nonempty (BCModel 2 s3E ≃+ ZMod 2) := by
  have key : ∀ (f : ℕ) (T : List ℕ), f = 0 → T = [2] →
      Nonempty (((Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) ≃+ ZMod 2) := by
    intro f T hf hT
    subst hf hT
    let _ : Unique (Fin [2].length) := inferInstanceAs (Unique (Fin 1))
    refine ⟨(AddEquiv.uniqueProd.trans
      (AddEquiv.piUnique (fun i : Fin [2].length => ZMod ([2].get i)))).trans ?_⟩
    exact (ZMod.ringEquivCongr (by rfl)).toAddEquiv
  obtain ⟨e⟩ := PresentedGroup.equiv_of_check S3rows S3bcCert S3bc_A S3bc_check
  obtain ⟨e'⟩ := key _ _ S3bc_invariants.1 S3bc_invariants.2
  exact PresentedGroup.nonempty_equiv_congr S3_shape.1 S3_shape.2 _ ⟨e.trans e'⟩

end SNFCert.BC

#print axioms SNFCert.BC.BC2_S3
