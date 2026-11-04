import SNFCert.BC.Stage.C2xS3
import SNFCert.Sparse.Soundness
import SNFCert.BC.RowAgree
import SNFCert.Data.Sparse.BCModelC2xS3

/-!
# `BC₂(C₂ × S₃) ≃ (ℤ/2)⁵ × ℤ/4`, from the definition (task C7)

Pipeline (see `docs/reports/C7_bc_step_e.md`):

1. `SNFCert/BC/Stage/C2xS3.lean` (generated literals + kernel theorems `computation = literal`) proves
   `c2s3E.tab.relationRows 2 = rowsL` and `(c2s3E.tab.symbols 2).length = 68`, i.e. the relation matrix of the
   *model* (163 × 68) is the literal `rowsL`;
2. `rowsAgree rowsL A = true` (`SNFCert/BC/RowAgree.lean`): the sparse, column-sorted data `A` of the certificate has
   the same coefficients as `rowsL`, hence the same relation matrix;
3. the sparse certificate `U A V = D` is checked (`SparseCertificate.check`), giving the group.
-/

open Matrix SNFCert SNFCert.Sparse

namespace SNFCert.BC

namespace C2S3cert

/-- The relation rows of the model of `BC₂(C₂ × S₃)`. -/
abbrev rows : List SparseRow := c2s3E.tab.relationRows 2

theorem rows_eq : rows = Stage.C2xS3.rowsL := by
  show c2s3E.tab.relationRows 2 = _
  rw [Stage.C2xS3.tab_eq]; exact Stage.C2xS3.rows_eq

theorem symbols_eq : c2s3E.tab.symbols 2 = Stage.C2xS3.symsAll := by
  rw [Stage.C2xS3.tab_eq]; exact Stage.C2xS3.symbols_eq

theorem shape : rows.length = 163 ∧ (c2s3E.tab.symbols 2).length = 68 := by
  rw [rows_eq, symbols_eq]; exact ⟨Stage.C2xS3.rows_length, Stage.C2xS3.symbols_length⟩

/-- The certificate data and the model's rows are the same matrix. -/
theorem rows_agree : rowsAgree Stage.C2xS3.rowsL Data.Sparse.BCModelC2xS3.A = true := by
  decide +kernel

def cert : SparseCertificate 163 68 where
  A := Data.Sparse.BCModelC2xS3.A
  U := Data.Sparse.BCModelC2xS3.U
  V := Data.Sparse.BCModelC2xS3.V
  Uinv := Data.Sparse.BCModelC2xS3.Uinv
  Vinv := Data.Sparse.BCModelC2xS3.Vinv
  T := Data.Sparse.BCModelC2xS3.T
  d := Data.Sparse.BCModelC2xS3.d

theorem cert_shape : cert.checkShape = true := by decide +kernel
theorem cert_UA : cert.checkUA = true := by decide +kernel
theorem cert_TV : cert.checkTV = true := by decide +kernel
theorem cert_UUinv : cert.checkUUinv = true := by decide +kernel
theorem cert_VVinv : cert.checkVVinv = true := by decide +kernel

theorem cert_check : cert.check = true :=
  SparseCertificate.check_of_parts cert_shape cert_UA cert_TV cert_UUinv cert_VVinv

theorem cert_invariants :
    freeRank (diagEntry (SparseMat.toMat 163 68 cert.D)) = 0 ∧
      torsionInvariants (diagEntry (SparseMat.toMat 163 68 cert.D)) = [2, 2, 2, 2, 2, 4] := by
  decide +kernel

/-- The relation matrix of the model is the certificate's `A`. -/
theorem relMatrix_eq : relMatrix 163 68 rows = SparseMat.toMat 163 68 cert.A := by
  rw [rows_eq]; exact (relMatrix_eq_of_rowsAgree rows_agree).trans rfl

/-- `ℤ^6`-shaped list of cyclic groups `ℤ/2 × … × ℤ/2 × ℤ/4`, rewritten as `(Fin 5 → ZMod 2) × ZMod 4`. -/
def snocAddEquiv {n : ℕ} (α : Fin (n + 1) → Type) [∀ i, AddCommGroup (α i)] :
    (α (Fin.last n) × (∀ i : Fin n, α (Fin.castSucc i))) ≃+ (∀ i, α i) :=
  { Fin.snocEquiv α with
    map_add' := by
      intro x y
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snocEquiv]
      · simp [Fin.snocEquiv] }

def groupEquiv :
    (Π i : Fin ([2, 2, 2, 2, 2, 4]).length, ZMod (([2, 2, 2, 2, 2, 4]).get i)) ≃+
      ((Fin 5 → ZMod 2) × ZMod 4) := by
  have e1 := (snocAddEquiv (n := 5) (fun i : Fin 6 => ZMod (([2, 2, 2, 2, 2, 4]).get i))).symm
  have e2 : (∀ i : Fin 5, ZMod (([2, 2, 2, 2, 2, 4]).get (Fin.castSucc i))) ≃+ (Fin 5 → ZMod 2) :=
    AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (by fin_cases i <;> rfl)).toAddEquiv
  exact e1.trans ((AddEquiv.prodComm).trans (AddEquiv.prodCongr e2 (AddEquiv.refl _)))

end C2S3cert

open C2S3cert in
/-- **`BC₂(C₂ × S₃) ≅ (ℤ/2)⁵ × ℤ/4`**, where `BC₂(C₂ × S₃)` is the group `BCModel 2 c2s3E` defined from the
definition of Tschinkel–Yang–Zhang for the Mathlib group `Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)`. -/
theorem BC2_C2S3 : Nonempty (BCModel 2 c2s3E ≃+ ((Fin 5 → ZMod 2) × ZMod 4)) := by
  obtain ⟨e⟩ := cert.sound_of_invariants cert_check _ cert_invariants.1 cert_invariants.2
  have e' : PresentedGroup 163 68 rows ≃+
      Π i : Fin ([2, 2, 2, 2, 2, 4]).length, ZMod (([2, 2, 2, 2, 2, 4]).get i) := by
    show Coker (relMatrix 163 68 rows) ≃+ _
    rw [relMatrix_eq]
    exact e
  obtain ⟨hm, hn⟩ := shape
  exact PresentedGroup.nonempty_equiv_congr hm hn _ ⟨e'.trans groupEquiv⟩

end SNFCert.BC

#print axioms SNFCert.BC.BC2_C2S3
