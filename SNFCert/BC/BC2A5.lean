import SNFCert.BC.StageF.A5.Glue
import SNFCert.Sparse.Soundness
import SNFCert.BC.RowAgree
import SNFCert.Data.Sparse.BCModelA5

/-!
# `BC₂(A₅) ≅ (ℤ/2)³`, from the definition (task R9)

Same pipeline as `BC2S4.lean` (task C7), with the FAST staging of `SNFCert/BC/Fast.lean` and `StageGenF.lean`:

1. `SNFCert/BC/StageF/A5/*.lean` (generated literals + kernel theorems `computation = literal`) prove
   `StageF.A5.rows_mem : ∀ x, x ∈ rowsL ↔ x ∈ a5E.tab.relationRows 2` (the staged list has exactly the members of the model's
   `relationRows`; it is *not* claimed to be the same list) and `(a5E.tab.symbols 2).length = 209`;
2. `rowsAgree rowsL A = true`: the sparse certificate data `A` has the same coefficients as `rowsL`;
3. the sparse certificate `U A V = D` is checked (`SparseCertificate.check`), giving the group;
4. `BCModel.nonempty_equiv_of_mem_iff` transports along "same members" (`PresentedGroup.equivOfMemIff`, i.e. equal row lattices).
-/

open Matrix SNFCert SNFCert.Sparse

namespace SNFCert.BC

namespace A5cert

open StageF.A5 in
theorem symbols_card : (a5E.tab.symbols 2).length = 209 := by
  rw [tab_eq, symbols_eq]; exact symbols_length

open StageF.A5 in
theorem rows_mem : ∀ x, x ∈ rowsL ↔ x ∈ a5E.tab.relationRows 2 := by
  rw [tab_eq]; exact StageF.A5.rows_mem

/-- The certificate data and the staged rows are the same matrix. -/
theorem rows_agree : rowsAgree StageF.A5.rowsL Data.Sparse.BCModelA5.A = true := by
  decide +kernel

def cert : SparseCertificate 2939 209 where
  A := Data.Sparse.BCModelA5.A
  U := Data.Sparse.BCModelA5.U
  V := Data.Sparse.BCModelA5.V
  Uinv := Data.Sparse.BCModelA5.Uinv
  Vinv := Data.Sparse.BCModelA5.Vinv
  T := Data.Sparse.BCModelA5.T
  d := Data.Sparse.BCModelA5.d

theorem cert_shape : cert.checkShape = true := by decide +kernel
theorem cert_UA : cert.checkUA = true := by decide +kernel
theorem cert_TV : cert.checkTV = true := by decide +kernel
theorem cert_UUinv : cert.checkUUinv = true := by decide +kernel
theorem cert_VVinv : cert.checkVVinv = true := by decide +kernel

theorem cert_check : cert.check = true :=
  SparseCertificate.check_of_parts cert_shape cert_UA cert_TV cert_UUinv cert_VVinv

theorem cert_invariants :
    freeRank (diagEntry (SparseMat.toMat 2939 209 cert.D)) = 0 ∧
      torsionInvariants (diagEntry (SparseMat.toMat 2939 209 cert.D)) = [2, 2, 2] := by
  decide +kernel

/-- The relation matrix of the staged rows is the certificate's `A`. -/
theorem relMatrix_eq : relMatrix 2939 209 StageF.A5.rowsL = SparseMat.toMat 2939 209 cert.A :=
  (relMatrix_eq_of_rowsAgree rows_agree).trans rfl

/-- `ℤ/2 × ℤ/2 × ℤ/2` as listed by the torsion invariants `[2, 2, 2]`, rewritten as `Fin 3 → ZMod 2`. -/
def groupEquiv :
    (Π i : Fin ([2, 2, 2]).length, ZMod (([2, 2, 2]).get i)) ≃+ (Fin 3 → ZMod 2) :=
  AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (by fin_cases i <;> rfl)).toAddEquiv

end A5cert

open A5cert in
/-- **`BC₂(A₅) ≅ (ℤ/2)³`**, where `BC₂(A₅)` is the group `BCModel 2 a5E` defined from the definition of
Tschinkel–Yang–Zhang for the Mathlib group `alternatingGroup (Fin 5)`. -/
theorem BC2_A5 : Nonempty (BCModel 2 a5E ≃+ (Fin 3 → ZMod 2)) := by
  obtain ⟨e⟩ := cert.sound_of_invariants cert_check _ cert_invariants.1 cert_invariants.2
  have e' : PresentedGroup 2939 209 StageF.A5.rowsL ≃+
      Π i : Fin ([2, 2, 2]).length, ZMod (([2, 2, 2]).get i) := by
    show Coker (relMatrix 2939 209 StageF.A5.rowsL) ≃+ _
    rw [relMatrix_eq]
    exact e
  have e'' : Nonempty (PresentedGroup StageF.A5.rowsL.length 209 StageF.A5.rowsL ≃+ (Fin 3 → ZMod 2)) :=
    PresentedGroup.nonempty_equiv_congr (m := 2939) (n := 209) StageF.A5.rows_length rfl _
      ⟨e'.trans groupEquiv⟩
  exact BCModel.nonempty_equiv_of_mem_iff 2 a5E symbols_card rows_mem _ e''

end SNFCert.BC

#print axioms SNFCert.BC.BC2_A5
