import Mathlib
import SNFCert.Roadmap.Thm52Sym

/-!
# R7 — Lemma B (roadmap item **L6**)

For characters `b, δ` of a finite group `H`:  `b` vanishes on `ker δ`  iff  `b ∈ ⟨δ⟩` (a power of `δ`).

This is the statement the paper uses "uniformly" in the proof of Theorem 5.2 (R4 §6.2, E5) to pass between the
side condition of relation (4.2) ("some `b_i ∈ ⟨b₁ − b₂⟩`") and the zero convention ("`β|_{H̄}` has a zero entry").
Mathlib has no annihilator/character-extension lemma for this (R4 §3); the proof here is by hand:
`δ(H)` is a finite subgroup of `Circle`, hence cyclic with generator `ζ = δ(h₀)`; `b` factors through `δ(H)`, so
`b(h₀)` is an `N`-th root of unity (`N = ord ζ`), hence a power of the primitive root `ζ`.

All statements PROVED (axioms at the end).
-/

namespace SNFCert.Roadmap.Thm52

open scoped Classical

variable {G : Type*} [Group G]

/-- A character `b` of `H` (extended by `1`) as a bundled homomorphism `H →* Circle`. -/
noncomputable def IsChr.hom {H : Subgroup G} {b : G → Circle} (hb : IsChr H b) : H →* Circle where
  toFun x := b x
  map_one' := by
    have := hb.2 1 H.one_mem 1 H.one_mem
    simpa using this
  map_mul' x y := hb.2 x x.2 y y.2

@[simp] theorem IsChr.hom_apply {H : Subgroup G} {b : G → Circle} (hb : IsChr H b) (x : H) :
    hb.hom x = b x := rfl

theorem fun_zpow_apply (δ : G → Circle) (m : ℤ) (x : G) : (δ ^ m) x = δ x ^ m := rfl

/-- Core of Lemma B, for homomorphisms into `Circle`: if `ker f ≤ ker g` (finite source) then `g = f ^ i`. -/
theorem hom_pow_of_ker {K : Type*} [Group K] [Finite K] {f g : K →* Circle}
    (h : ∀ x, f x = 1 → g x = 1) : ∃ i : ℕ, ∀ x, g x = (f x) ^ i := by
  haveI : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hcyc : IsCyclic f.range :=
    isCyclic_of_injective_ringHom (Circle.coeHom.comp f.range.subtype)
      (Circle.coe_injective.comp Subtype.val_injective)
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := f.range)
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : K, f h₀ = ζ.1 := ζ.2
  haveI := hcyc
  haveI : NeZero (orderOf ζ) := ⟨(orderOf_pos ζ).ne'⟩
  have hw : (g h₀) ^ orderOf ζ = 1 := by
    have h1 : f (h₀ ^ orderOf ζ) = 1 := by
      rw [map_pow, hh₀, ← Subgroup.coe_pow, pow_orderOf_eq_one]
      rfl
    have := h _ h1
    rwa [map_pow] at this
  have hprim : IsPrimitiveRoot (Circle.coeHom ζ.1) (orderOf ζ) := by
    have := IsPrimitiveRoot.orderOf (Circle.coeHom ζ.1)
    rwa [orderOf_injective Circle.coeHom Circle.coe_injective ζ.1, Subgroup.orderOf_coe] at this
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (ξ := Circle.coeHom (g h₀))
    (by rw [← map_pow, hw, map_one])
  have hi' : ζ.1 ^ i = g h₀ := by
    apply Circle.coe_injective
    exact (map_pow Circle.coeHom ζ.1 i).symm.trans hi
  refine ⟨i, fun x => ?_⟩
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hζ ⟨f x, ⟨x, rfl⟩⟩)
  have hj' : ζ.1 ^ j = f x := by simpa [Subgroup.coe_zpow] using congrArg Subtype.val hj
  have hk : f (x * h₀ ^ (-j)) = 1 := by
    rw [map_mul, map_zpow, hh₀, ← hj', ← zpow_add, add_neg_cancel, zpow_zero]
  have hk2 := h _ hk
  rw [map_mul, map_zpow, zpow_neg] at hk2
  have hgx : g x = (g h₀) ^ j := mul_inv_eq_one.1 hk2
  rw [hgx, ← hi', ← hj']
  simp only [← zpow_natCast, ← zpow_mul]
  congr 1
  exact mul_comm _ _

/-- **Lemma B** (roadmap L6; R4 §6.2 E5).  For characters `b, δ` of a finite subgroup `H`:
`(∀ x ∈ H, δ x = 1 → b x = 1) ↔ ∃ m : ℤ, b = δ ^ m`  (`δ ^ m` is the `m`-th power in the group of characters;
in the paper's additive notation: `b ∈ ⟨δ⟩`).  Both sides are statements about functions `G → Circle` extended by `1`. -/
theorem lemmaB [Finite G] {H : Subgroup G} {b δ : G → Circle} (hb : IsChr H b) (hδ : IsChr H δ) :
    (∀ x ∈ H, δ x = 1 → b x = 1) ↔ ∃ m : ℤ, b = δ ^ m := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hom_pow_of_ker (f := hδ.hom) (g := hb.hom)
      (fun x hx => h x x.2 hx)
    refine ⟨i, funext fun x => ?_⟩
    by_cases hx : x ∈ H
    · have := hi ⟨x, hx⟩
      simpa [fun_zpow_apply] using this
    · rw [hb.1 x hx, fun_zpow_apply, hδ.1 x hx, one_zpow]
  · rintro ⟨m, rfl⟩ x _ hx
    rw [fun_zpow_apply, hx, one_zpow]

end SNFCert.Roadmap.Thm52

#print axioms SNFCert.Roadmap.Thm52.lemmaB
#print axioms SNFCert.Roadmap.Thm52.hom_pow_of_ker
