import HexSmithTheory
import SNFCert.Torsion

/-!
# Bridge: hex's `SmithQuotient` ⟹ our Theorem-2 target type (full-rank case `rank = n`)

* hex  : `SmithQuotient A r d := ((Fin n → ℤ) ⧸ span ℤ (range A)) ≃ₗ[ℤ] (Fin (n - r) → ℤ) × ⨁ i : Fin r, ℤ ⧸ span {d i}`
* ours : `Coker A ≃+ (Fin (freeRank d) → ℤ) × Π i : Fin (torsionInvariants d).length, ZMod ((torsionInvariants d).get i)`
  with `Coker A = (Fin n → ℤ) ⧸ rowSpan A`, `rowSpan A = range A.vecMulLinear`, `d = diagEntry D`.

Everything below is proved, no `sorry`.  Only the case `r = n` (rank = number of columns) is bridged: it
covers all the certificates of this project (they all have `free = 0`, i.e. finite groups).
-/

open Matrix SNFCert
open scoped DirectSum

namespace HexProbe

variable {m n : ℕ}

/-- Our `rowSpan` (range of `vecMulLinear`) is hex's `span ℤ (range A)` (span of the rows). -/
theorem rowSpan_eq_span (A : Matrix (Fin m) (Fin n) ℤ) :
    rowSpan A = Submodule.span ℤ (Set.range A) := by
  unfold rowSpan
  rw [range_vecMulLinear]
  rfl

/-- Direct sum of cyclic ℤ-modules as a product of `ZMod`s. -/
noncomputable def dsumCyclicEquivPi {r : ℕ} (d : Fin r → ℤ) :
    (⨁ i : Fin r, ℤ ⧸ Ideal.span ({d i} : Set ℤ)) ≃+ Π i, ZMod (d i).natAbs :=
  (DirectSum.linearEquivFunOnFintype ℤ _ _).toAddEquiv.trans
    (AddEquiv.piCongrRight fun i => (Int.quotientSpanEquivZMod (d i)).toAddEquiv)

/-- hex ⟹ ours, step 1 (`rank = n`): `Coker A ≃+ Π_j ℤ/|d_j|` (our Theorem 1 target). -/
noncomputable def hexToPi (A : Matrix (Fin m) (Fin n) ℤ) (d : Fin n → ℤ)
    (e : HexSmithTheory.SmithQuotient A n d) : Coker A ≃+ Π j, ZMod (d j).natAbs :=
  haveI : IsEmpty (Fin (n - n)) := ⟨fun i => by have := i.2; omega⟩
  ((Submodule.quotEquivOfEq _ _ (rowSpan_eq_span A)).toAddEquiv.trans e.toAddEquiv).trans
    (AddEquiv.uniqueProd.trans (dsumCyclicEquivPi d))

/-- hex ⟹ ours, step 2: exactly the target type of our Theorem 2 (`cokerEquivFreeTorsion`),
with `diagEntry D` replaced by hex's factor vector `d`. -/
noncomputable def hexToFreeTorsion (A : Matrix (Fin m) (Fin n) ℤ) (d : Fin n → ℤ)
    (e : HexSmithTheory.SmithQuotient A n d) :
    Coker A ≃+ (Fin (freeRank d) → ℤ) ×
      Π i : Fin (torsionInvariants d).length, ZMod ((torsionInvariants d).get i) :=
  (hexToPi A d e).trans (piZModEquivFreeTorsion d)

/-- The same as a statement mirroring `coker_equiv_free_prod_torsion`. -/
theorem hex_equiv_free_prod_torsion (A : Matrix (Fin m) (Fin n) ℤ) (d : Fin n → ℤ)
    (e : Nonempty (HexSmithTheory.SmithQuotient A n d)) :
    Nonempty (Coker A ≃+ (Fin (freeRank d) → ℤ) ×
      Π i : Fin (torsionInvariants d).length, ZMod ((torsionInvariants d).get i)) :=
  e.elim fun e => ⟨hexToFreeTorsion A d e⟩

end HexProbe
