import HexProbe.Bridge.Generic
import HexProbe.Smith.S3
import HexProbe.Data.S3
import SNFCert.Instances

/-!
# `S3`: our group theorem `S3_group` re-derived from hex's `by smith`

Chain: hex's `smith` tactic proves `SmithQuotient A 7 d` for the literal matrix `A`; the bridge
(`HexProbe.hexToFreeTorsion`) turns it into our Theorem-2 type; three kernel-checked equalities tie hex's
objects to ours:
* `S3_rows_eq`     : the list data fed to hex's checker is our `Data.S3.A` (exported from Julia),
* `S3_matrix_eq`   : the literal `!![…]` matrix given to `smith` is `toMat … Data.S3.A`,
* `S3_diag_eq`     : hex's factor vector `d` is the diagonal of our Julia `D` (`diagEntry`).
-/

open Matrix SNFCert HexSmithTheory

namespace HexProbe

theorem S3_rows_eq : HexProbe.Data.S3.rows = Data.S3.A := by decide +kernel

theorem S3_matrix_eq : HexProbe.Lit.AS3 = toMat 10 7 Data.S3.A := by decide +kernel

theorem S3_diag_eq : diagEntry (toMat 10 7 Data.S3.D) = ![1, 1, 1, 1, 1, 1, 2] := by decide +kernel

theorem S3_invariants :
    freeRank ![1, 1, 1, 1, 1, 1, 2] = 0 ∧ torsionInvariants ![1, 1, 1, 1, 1, 1, 2] = [2] := by decide +kernel

/-- Our `S3_group` (statement copied verbatim from `SNFCert/Instances*.lean`), proved from hex's `smith`. -/
theorem S3_group_via_hex :
    Nonempty (Coker (toMat 10 7 Data.S3.A) ≃+ ZMod 2) := by
  have h := hex_equiv_free_prod_torsion _ _ S3_smith
  rw [S3_matrix_eq] at h
  obtain ⟨e⟩ := h
  have key : ∀ (f : ℕ) (T : List ℕ), f = 0 → T = [2] →
      Nonempty (((Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) ≃+ ZMod 2) := by
    intro f T hf hT
    subst hf hT
    let _ : Unique (Fin [2].length) := inferInstanceAs (Unique (Fin 1))
    refine ⟨(AddEquiv.uniqueProd.trans
      (AddEquiv.piUnique (fun i : Fin [2].length => ZMod ([2].get i)))).trans ?_⟩
    exact (ZMod.ringEquivCongr (by rfl)).toAddEquiv
  obtain ⟨e'⟩ := key _ _ S3_invariants.1 S3_invariants.2
  exact ⟨e.trans e'⟩

/-- Sanity: both routes give the same statement (ours is `SNFCert.S3_group`). -/
example : Nonempty (Coker (toMat 10 7 Data.S3.A) ≃+ ZMod 2) := SNFCert.S3_group

#print axioms S3_group_via_hex
#print axioms SNFCert.S3_group

end HexProbe
