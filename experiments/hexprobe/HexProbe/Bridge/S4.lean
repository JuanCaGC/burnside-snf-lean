import HexProbe.Bridge.Generic
import HexProbe.Smith.S4
import HexProbe.Data.S4
import SNFCert.Instances

/-!
# `S4`: our group theorem `S4_group` re-derived from hex's `by smith`

Chain: hex's `smith` tactic proves `SmithQuotient A 32 d` for the literal matrix `A`; the bridge
(`HexProbe.hexToFreeTorsion`) turns it into our Theorem-2 type; three kernel-checked equalities tie hex's
objects to ours:
* `S4_rows_eq`     : the list data fed to hex's checker is our `Data.S4.A` (exported from Julia),
* `S4_matrix_eq`   : the literal `!![…]` matrix given to `smith` is `toMat … Data.S4.A`,
* `S4_diag_eq`     : hex's factor vector `d` is the diagonal of our Julia `D` (`diagEntry`).
-/

open Matrix SNFCert HexSmithTheory

namespace HexProbe

theorem S4_rows_eq : HexProbe.Data.S4.rows = Data.S4.A := by decide +kernel

theorem S4_matrix_eq : HexProbe.Lit.AS4 = toMat 54 32 Data.S4.A := by decide +kernel

theorem S4_diag_eq : diagEntry (toMat 54 32 Data.S4.D) = ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2] := by decide +kernel

theorem S4_invariants :
    freeRank ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2] = 0 ∧ torsionInvariants ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2] = [2, 2, 2] := by decide +kernel

/-- Our `S4_group` (statement copied verbatim from `SNFCert/Instances*.lean`), proved from hex's `smith`. -/
theorem S4_group_via_hex :
    Nonempty (Coker (toMat 54 32 Data.S4.A) ≃+ (Fin 3 → ZMod 2)) := by
  have h := hex_equiv_free_prod_torsion _ _ S4_smith
  rw [S4_matrix_eq] at h
  obtain ⟨e⟩ := h
  have key : ∀ (f : ℕ) (T : List ℕ), f = 0 → T = [2, 2, 2] →
      Nonempty (((Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) ≃+ (Fin 3 → ZMod 2)) := by
    intro f T hf hT
    subst hf hT
    exact ⟨AddEquiv.uniqueProd.trans
      (AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (by fin_cases i <;> rfl)).toAddEquiv)⟩
  obtain ⟨e'⟩ := key _ _ S4_invariants.1 S4_invariants.2
  exact ⟨e.trans e'⟩

/-- Sanity: both routes give the same statement (ours is `SNFCert.S4_group`). -/
example : Nonempty (Coker (toMat 54 32 Data.S4.A) ≃+ (Fin 3 → ZMod 2)) := SNFCert.S4_group

#print axioms S4_group_via_hex
#print axioms SNFCert.S4_group

end HexProbe
