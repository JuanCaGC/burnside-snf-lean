import SNFCert.BC.Stage.S4
import SNFCert.Sparse.Soundness
import SNFCert.BC.RowAgree
import SNFCert.Data.Sparse.BCModelS4

/-!
# `BC₂(S₄) ≃ (ℤ/2)³`, from the definition (task C7)

Pipeline (see `docs/reports/C7_bc_step_e.md`):

1. `SNFCert/BC/Stage/S4.lean` (generated literals + kernel theorems `computation = literal`) proves
   `s4E.tab.relationRows 2 = rowsL` and `(s4E.tab.symbols 2).length = 107`, i.e. the relation matrix of the
   *model* (542 × 107) is the literal `rowsL`;
2. `rowsAgree rowsL A = true` (`SNFCert/BC/RowAgree.lean`): the sparse, column-sorted data `A` of the certificate has
   the same coefficients as `rowsL`, hence the same relation matrix;
3. the sparse certificate `U A V = D` is checked (`SparseCertificate.check`), giving the group.
-/

open Matrix SNFCert SNFCert.Sparse

namespace SNFCert.BC

namespace S4cert

/-- The relation rows of the model of `BC₂(S₄)`. -/
abbrev rows : List SparseRow := s4E.tab.relationRows 2

theorem rows_eq : rows = Stage.S4.rowsL := by
  show s4E.tab.relationRows 2 = _
  rw [Stage.S4.tab_eq]; exact Stage.S4.rows_eq

theorem symbols_eq : s4E.tab.symbols 2 = Stage.S4.symsAll := by
  rw [Stage.S4.tab_eq]; exact Stage.S4.symbols_eq

theorem shape : rows.length = 542 ∧ (s4E.tab.symbols 2).length = 107 := by
  rw [rows_eq, symbols_eq]; exact ⟨Stage.S4.rows_length, Stage.S4.symbols_length⟩

/-- The certificate data and the model's rows are the same matrix. -/
theorem rows_agree : rowsAgree Stage.S4.rowsL Data.Sparse.BCModelS4.A = true := by
  decide +kernel

def cert : SparseCertificate 542 107 where
  A := Data.Sparse.BCModelS4.A
  U := Data.Sparse.BCModelS4.U
  V := Data.Sparse.BCModelS4.V
  Uinv := Data.Sparse.BCModelS4.Uinv
  Vinv := Data.Sparse.BCModelS4.Vinv
  T := Data.Sparse.BCModelS4.T
  d := Data.Sparse.BCModelS4.d

theorem cert_shape : cert.checkShape = true := by decide +kernel
theorem cert_UA : cert.checkUA = true := by decide +kernel
theorem cert_TV : cert.checkTV = true := by decide +kernel
theorem cert_UUinv : cert.checkUUinv = true := by decide +kernel
theorem cert_VVinv : cert.checkVVinv = true := by decide +kernel

theorem cert_check : cert.check = true :=
  SparseCertificate.check_of_parts cert_shape cert_UA cert_TV cert_UUinv cert_VVinv

theorem cert_invariants :
    freeRank (diagEntry (SparseMat.toMat 542 107 cert.D)) = 0 ∧
      torsionInvariants (diagEntry (SparseMat.toMat 542 107 cert.D)) = [2, 2, 2] := by
  decide +kernel

/-- The relation matrix of the model is the certificate's `A`. -/
theorem relMatrix_eq : relMatrix 542 107 rows = SparseMat.toMat 542 107 cert.A := by
  rw [rows_eq]; exact (relMatrix_eq_of_rowsAgree rows_agree).trans rfl

/-- `ℤ/2 × ℤ/2 × ℤ/2` as listed by the torsion invariants `[2, 2, 2]`, rewritten as `Fin 3 → ZMod 2`. -/
def groupEquiv :
    (Π i : Fin ([2, 2, 2]).length, ZMod (([2, 2, 2]).get i)) ≃+ (Fin 3 → ZMod 2) :=
  AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (by fin_cases i <;> rfl)).toAddEquiv

end S4cert

open S4cert in
/-- **`BC₂(S₄) ≅ (ℤ/2)³`**, where `BC₂(S₄)` is the group `BCModel 2 s4E` defined from the
definition of Tschinkel–Yang–Zhang for the Mathlib group `Equiv.Perm (Fin 4)`. -/
theorem BC2_S4 : Nonempty (BCModel 2 s4E ≃+ (Fin 3 → ZMod 2)) := by
  obtain ⟨e⟩ := cert.sound_of_invariants cert_check _ cert_invariants.1 cert_invariants.2
  have e' : PresentedGroup 542 107 rows ≃+
      Π i : Fin ([2, 2, 2]).length, ZMod (([2, 2, 2]).get i) := by
    show Coker (relMatrix 542 107 rows) ≃+ _
    rw [relMatrix_eq]
    exact e
  obtain ⟨hm, hn⟩ := shape
  exact PresentedGroup.nonempty_equiv_congr hm hn _ ⟨e'.trans groupEquiv⟩

end SNFCert.BC

#print axioms SNFCert.BC.BC2_S4
