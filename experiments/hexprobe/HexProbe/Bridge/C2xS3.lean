import HexProbe.Bridge.Generic
import HexProbe.Smith.C2xS3
import HexProbe.Data.C2xS3
import SNFCert.InstancesC2S3

/-!
# `C2xS3`: our group theorem `C2S3_group` re-derived from hex's `by smith`

Chain: hex's `smith` tactic proves `SmithQuotient A 42 d` for the literal matrix `A`; the bridge
(`HexProbe.hexToFreeTorsion`) turns it into our Theorem-2 type; three kernel-checked equalities tie hex's
objects to ours:
* `C2xS3_rows_eq`     : the list data fed to hex's checker is our `Data.C2xS3.A` (exported from Julia),
* `C2xS3_matrix_eq`   : the literal `!![…]` matrix given to `smith` is `toMat … Data.C2xS3.A`,
* `C2xS3_diag_eq`     : hex's factor vector `d` is the diagonal of our Julia `D` (`diagEntry`).
-/

open Matrix SNFCert HexSmithTheory

namespace HexProbe

theorem C2xS3_rows_eq : HexProbe.Data.C2xS3.rows = Data.C2xS3.A := by decide +kernel

theorem C2xS3_matrix_eq : HexProbe.Lit.AC2xS3 = toMat 59 42 Data.C2xS3.A := by decide +kernel

theorem C2xS3_diag_eq : diagEntry (toMat 59 42 Data.C2xS3.D) = ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 4] := by decide +kernel

theorem C2xS3_invariants :
    freeRank ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 4] = 0 ∧ torsionInvariants ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 4] = [2, 2, 2, 2, 2, 4] := by decide +kernel

/-- Our `C2S3_group` (statement copied verbatim from `SNFCert/Instances*.lean`), proved from hex's `smith`. -/
theorem C2xS3_group_via_hex :
    Nonempty (Coker (toMat 59 42 Data.C2xS3.A) ≃+ ((Fin 5 → ZMod 2) × ZMod 4)) := by
  have h := hex_equiv_free_prod_torsion _ _ C2xS3_smith
  rw [C2xS3_matrix_eq] at h
  obtain ⟨e⟩ := h
  have key : ∀ (f : ℕ) (T : List ℕ), f = 0 → T = [2, 2, 2, 2, 2, 4] →
      Nonempty (((Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) ≃+ ((Fin 5 → ZMod 2) × ZMod 4)) := by
    intro f T hf hT
    subst hf hT
    refine ⟨AddEquiv.uniqueProd.trans
      ((addPiSplitLast (fun i : Fin 6 => ZMod ([2, 2, 2, 2, 2, 4].get i))).trans ?_)⟩
    exact AddEquiv.prodCongr
      (AddEquiv.piCongrRight fun i =>
        (ZMod.ringEquivCongr (by fin_cases i <;> rfl)).toAddEquiv)
      (ZMod.ringEquivCongr (by rfl)).toAddEquiv
  obtain ⟨e'⟩ := key _ _ C2xS3_invariants.1 C2xS3_invariants.2
  exact ⟨e.trans e'⟩

/-- Sanity: both routes give the same statement (ours is `SNFCert.C2S3_group`). -/
example : Nonempty (Coker (toMat 59 42 Data.C2xS3.A) ≃+ ((Fin 5 → ZMod 2) × ZMod 4)) := SNFCert.C2S3_group

#print axioms C2xS3_group_via_hex
#print axioms SNFCert.C2S3_group

end HexProbe
