import Mathlib
import SNFCert.Roadmap.Thm52Rel

/-!
# R7 — non-vacuity check: an explicit symbol of `SC₁(C₂)`

`G = C₂ = Multiplicative (ZMod 2)`, `H = Y = G`, `β = {χ}` with `χ` the sign character.  This shows that `Sym` is
inhabited by the expected object (the paper's `(C₂, C₂, (1))`), so the structure is not an accidentally empty type.
-/

namespace SNFCert.Roadmap.Thm52

/-- The sign character of `C₂ = Multiplicative (ZMod 2)` as a function to `Circle`. -/
noncomputable def signChr : Multiplicative (ZMod 2) → Circle := fun x => if x = 1 then 1 else -1

theorem signChr_mul (x y : Multiplicative (ZMod 2)) : signChr (x * y) = signChr x * signChr y := by
  have h : (-1 : Circle) * -1 = 1 := Circle.ext (by simp)
  have h2 : ∀ x y : Multiplicative (ZMod 2), x ≠ 1 → y ≠ 1 → x * y = 1 := by decide
  by_cases hx : x = 1 <;> by_cases hy : y = 1
  · simp [signChr, hx, hy]
  · simp [signChr, hx, hy]
  · simp [signChr, hx, hy]
  · simp [signChr, hx, hy, h2 x y hx hy, h]

theorem signChr_isChr : IsChr (⊤ : Subgroup (Multiplicative (ZMod 2))) signChr :=
  ⟨fun g hg => absurd trivial hg, fun x _ y _ => signChr_mul x y⟩

theorem signChr_ne_one : signChr ≠ 1 := by
  intro h
  have := congrFun h (Multiplicative.ofAdd 1)
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp only [signChr, if_neg h1, Pi.one_apply] at this
  exact Circle.neg_ne_self 1 (by simpa using this)

/-- The symbol `(C₂, C₂, (sign))` of `SC₁(C₂)`. -/
noncomputable def c2Sym : Sym (Multiplicative (ZMod 2)) 1 where
  H := ⊤
  Y := ⊤
  hHY := le_rfl
  hY := fun y _ => Subgroup.mem_centralizer_iff.2 fun h _ => mul_comm h y
  β := {signChr}
  isChr := fun b hb => by rw [Multiset.mem_singleton.1 hb]; exact signChr_isChr
  ne_one := fun b hb => by rw [Multiset.mem_singleton.1 hb]; exact signChr_ne_one
  card_pos := by simp
  card_le := by simp
  gen := fun x _ hx => by
    have := hx signChr (Multiset.mem_singleton_self _)
    by_contra hne
    simp only [signChr, if_neg hne] at this
    exact Circle.neg_ne_self 1 (by simpa using this)

end SNFCert.Roadmap.Thm52

#print axioms SNFCert.Roadmap.Thm52.c2Sym
