import SNFCert.Checker
import SNFCert.SparseSmall
import SNFCert.Data.C2S3

/-!
# The certificate for BC₂(C₂ × S₃)

New certificate, generated for this project (not from `~/Groups/bc/snf_certificates.txt`) by
`scripts/gen_c2s3_cert.jl`, which `include`s the Julia implementation read-only; output
`certs/c2s3_certificate.txt` (12 `[H,Y]` blocks, A is 59 × 42) → `scripts/export_snf.py` →
`SNFCert/Data/C2S3.lean`.  The group is the one of `validate.jl` (`group_C2S3`, paper §6.5).

**What is NOT proved here**: that `Data.C2xS3.A` is the relation matrix of `BC₂(C₂ × S₃)` in
Theorem 5.2 of Tschinkel–Yang–Zhang (arXiv:2112.12801).  `C2S3_group` proves the matrix's cokernel is
`(ℤ/2)⁵ × ℤ/4`; `BC2_C2S3` and `thm52_C2S3_iso_BCModel` separately establish the model result and the group isomorphism.
-/

open Matrix

namespace SNFCert

/-- Split off the last coordinate of a product indexed by `Fin (n+1)`. -/
def addPiSplitLast {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, AddCommGroup (G i)] :
    (Π i, G i) ≃+ (Π i : Fin n, G i.castSucc) × G (Fin.last n) :=
  { ((Fin.snocEquiv G).symm.trans (Equiv.prodComm _ _)) with map_add' := fun _ _ => rfl }

theorem C2S3_wf :
    WF 59 42 Data.C2xS3.A && WF 59 59 Data.C2xS3.U && WF 42 42 Data.C2xS3.V &&
      WF 59 42 Data.C2xS3.D && WF 59 59 Data.C2xS3.Uinv && WF 42 42 Data.C2xS3.Vinv = true := by decide +kernel

-- Entries below were read off `certs/c2s3_certificate.txt` directly (0-based).
example : toMat 59 42 Data.C2xS3.A 0 0 = -1 := by rfl
example : toMat 59 42 Data.C2xS3.A 58 41 = 1 := by rfl
example : toMat 59 42 Data.C2xS3.A 0 41 = 0 := by rfl
example : toMat 59 42 Data.C2xS3.A 58 0 = 0 := by rfl
example : toMat 59 42 Data.C2xS3.A 16 16 = 1 := by rfl
example : toMat 59 42 Data.C2xS3.A 28 24 = 1 := by rfl
example : toMat 59 42 Data.C2xS3.A 38 31 = 1 := by rfl
example : toMat 59 42 Data.C2xS3.A 47 41 = -1 := by rfl
example : toMat 59 59 Data.C2xS3.U 0 0 = -1 := by rfl
example : toMat 59 59 Data.C2xS3.U 58 58 = 1 := by rfl
example : toMat 59 59 Data.C2xS3.U 0 58 = 0 := by rfl
example : toMat 59 59 Data.C2xS3.U 58 0 = 0 := by rfl
example : toMat 59 59 Data.C2xS3.U 21 31 = 1 := by rfl
example : toMat 59 59 Data.C2xS3.U 28 32 = -1 := by rfl
example : toMat 59 59 Data.C2xS3.U 34 43 = -1 := by rfl
example : toMat 59 59 Data.C2xS3.U 47 31 = 1 := by rfl
example : toMat 42 42 Data.C2xS3.V 0 0 = 1 := by rfl
example : toMat 42 42 Data.C2xS3.V 41 41 = 2 := by rfl
example : toMat 42 42 Data.C2xS3.V 0 41 = 0 := by rfl
example : toMat 42 42 Data.C2xS3.V 41 0 = 0 := by rfl
example : toMat 42 42 Data.C2xS3.V 17 17 = 1 := by rfl
example : toMat 42 42 Data.C2xS3.V 26 24 = 1 := by rfl
example : toMat 42 42 Data.C2xS3.V 31 41 = 1 := by rfl
example : toMat 42 42 Data.C2xS3.V 36 40 = -1 := by rfl
example : toMat 59 42 Data.C2xS3.D 0 0 = 1 := by rfl
example : toMat 59 42 Data.C2xS3.D 58 41 = 0 := by rfl
example : toMat 59 42 Data.C2xS3.D 0 41 = 0 := by rfl
example : toMat 59 42 Data.C2xS3.D 58 0 = 0 := by rfl
example : toMat 59 42 Data.C2xS3.D 8 8 = 1 := by rfl
example : toMat 59 42 Data.C2xS3.D 16 16 = 1 := by rfl
example : toMat 59 42 Data.C2xS3.D 25 25 = 1 := by rfl
example : toMat 59 42 Data.C2xS3.D 33 33 = 1 := by rfl

def C2S3cert : Certificate 59 42 where
  A := toMat 59 42 Data.C2xS3.A
  U := toMat 59 59 Data.C2xS3.U
  V := toMat 42 42 Data.C2xS3.V
  D := toMat 59 42 Data.C2xS3.D
  Uinv := toMat 59 59 Data.C2xS3.Uinv
  Vinv := toMat 42 42 Data.C2xS3.Vinv

/-- (R1) The dense data `Data.C2xS3.*` is exactly the dense view of the sparse data `Data.Sparse.C2xS3.*`.
Plain structural list equality, evaluated by the kernel in a fraction of a second. -/
theorem C2S3_dense_eq :
    Sparse.SparseMat.toDense 59 42 Data.Sparse.C2xS3.A = Data.C2xS3.A ∧
    Sparse.SparseMat.toDense 59 59 Data.Sparse.C2xS3.U = Data.C2xS3.U ∧
    Sparse.SparseMat.toDense 42 42 Data.Sparse.C2xS3.V = Data.C2xS3.V ∧
    Sparse.SparseMat.toDense 59 42 (Sparse.diagS 59 Data.Sparse.C2xS3.d) = Data.C2xS3.D ∧
    Sparse.SparseMat.toDense 59 59 Data.Sparse.C2xS3.Uinv = Data.C2xS3.Uinv ∧
    Sparse.SparseMat.toDense 42 42 Data.Sparse.C2xS3.Vinv = Data.C2xS3.Vinv := by decide +kernel

/-- Kernel evaluation, but of the *sparse* certificate (`SNFCert/SparseSmall.lean`, a fraction of a second), transported to
the dense `Certificate` by `Sparse.check_of_dense` and `C2S3_dense_eq`.  (Before Task R1 each of the four conjuncts of `check`
was a dense `decide +kernel` of Mathlib matrix products: 10 s to 4 min and 11-12 GB per file.) -/
theorem C2S3_check : C2S3cert.check = true :=
  Sparse.check_of_dense Sparse.C2xS3scert Sparse.C2xS3_sparse_check _ _ _ _ _ _
    C2S3_dense_eq.1 C2S3_dense_eq.2.1 C2S3_dense_eq.2.2.1 C2S3_dense_eq.2.2.2.1
    C2S3_dense_eq.2.2.2.2.1 C2S3_dense_eq.2.2.2.2.2

theorem C2S3_UAV : C2S3cert.U * C2S3cert.A * C2S3cert.V = C2S3cert.D := (Certificate.check_parts C2S3_check).1
theorem C2S3_UUinv : C2S3cert.U * C2S3cert.Uinv = 1 := (Certificate.check_parts C2S3_check).2.1
theorem C2S3_VVinv : C2S3cert.V * C2S3cert.Vinv = 1 := (Certificate.check_parts C2S3_check).2.2.1
theorem C2S3_diag : IsDiagRect C2S3cert.D := (Certificate.check_parts C2S3_check).2.2.2

/-- Sanity: the diagonal also satisfies the divisibility chain. -/
theorem C2S3_checkSmith : C2S3cert.checkSmith = true := by
  unfold Certificate.checkSmith
  rw [C2S3_check, Bool.true_and]
  decide +kernel

theorem C2S3_invariants :
    freeRank (diagEntry (toMat 59 42 Data.C2xS3.D)) = 0 ∧
      torsionInvariants (diagEntry (toMat 59 42 Data.C2xS3.D)) = [2, 2, 2, 2, 2, 4] := by
  decide +kernel

/-- `ℤ⁴² / rowspan(A)` for the exported `A` (59×42) is `(ℤ/2)⁵ × ℤ/4`. -/
theorem C2S3_group :
    Nonempty (Coker (toMat 59 42 Data.C2xS3.A) ≃+ ((Fin 5 → ZMod 2) × ZMod 4)) := by
  obtain ⟨e⟩ := C2S3cert.sound C2S3_check
  have key : ∀ (f : ℕ) (T : List ℕ), f = 0 → T = [2, 2, 2, 2, 2, 4] →
      Nonempty (((Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) ≃+
        ((Fin 5 → ZMod 2) × ZMod 4)) := by
    intro f T hf hT
    subst hf hT
    refine ⟨AddEquiv.uniqueProd.trans
      ((addPiSplitLast (fun i : Fin 6 => ZMod ([2, 2, 2, 2, 2, 4].get i))).trans ?_)⟩
    exact AddEquiv.prodCongr
      (AddEquiv.piCongrRight fun i =>
        (ZMod.ringEquivCongr (by fin_cases i <;> rfl)).toAddEquiv)
      (ZMod.ringEquivCongr (by rfl)).toAddEquiv
  obtain ⟨e'⟩ := key _ _ C2S3_invariants.1 C2S3_invariants.2
  exact ⟨e.trans e'⟩

end SNFCert
