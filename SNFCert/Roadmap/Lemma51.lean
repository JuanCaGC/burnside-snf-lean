import Mathlib
import SNFCert.Roadmap.Lemma51Maps

/-!
# Lemma 5.1 (paper §5), milestones M3–M4: the isomorphism `B_n([H,Y]) ≃ B_n(H)/(C_{(H,Y)})`

`Blk n i` is the summand of `BCprime_decomp` for the class `i`: the free abelian group on the symbols of that class modulo the
relations of `BC′_n(G)` lying in it.  `lemma51` shows that for the class `[H,Y]` of a pair with `H ≤ Y ≤ C_G(H)`, `H ≠ ⊥`, it is isomorphic to
`BnQuot H Y n = B_n(H)/(C_{(H,Y)})` (`Lemma51Def.lean`), by the map `F` (paper (5.4), `Lemma51Maps.lean`) and its inverse `G`
(strip the zeros).  See `docs/reports/lemma51_plan.md`.
-/

namespace SNFCert.Roadmap.Thm52

open scoped Classical

variable {G : Type*} [Group G] {n : ℕ}

/-- The class `[H, Y]` as an element of the quotient used by `BCprime_decomp`. -/
def clsOf (H Y : Subgroup G) : Quot (ClsRel (G := G)) := Quot.mk _ (H, Y)

/-- **REVIEW:** the summand `B_n([H,Y])` of (5.2) for the class `i`, exactly as in `BCprime_decomp`. -/
abbrev Blk (n : ℕ) (i : Quot (ClsRel (G := G))) :=
  ({s : Sym G n // symClass s = i} →₀ ℤ) ⧸
    (relBC false : Submodule ℤ (FreeSym G n)).comap (embed (symClass (G := G) (n := n)) i)

theorem embed_single (i : Quot (ClsRel (G := G))) (t : {s : Sym G n // symClass s = i}) :
    embed (symClass (G := G) (n := n)) i (Finsupp.single t 1) = Finsupp.single t.1 1 := by
  simp [embed, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The class in `Blk n i` of a symbol `t` of the class `i`. -/
noncomputable def bk {i : Quot (ClsRel (G := G))} (t : Sym G n) (h : symClass t = i) : Blk n i :=
  Submodule.Quotient.mk (Finsupp.single ⟨t, h⟩ 1)

theorem bk_eq {i : Quot (ClsRel (G := G))} (t t' : Sym G n) (h : symClass t = i) (h' : symClass t' = i)
    (hr : Finsupp.single t 1 - Finsupp.single t' 1 ∈ (relBC false : Submodule ℤ (FreeSym G n))) :
    bk t h = bk t' h' := by
  unfold bk
  rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub, embed_single, embed_single]
  exact hr

theorem bk_zero {i : Quot (ClsRel (G := G))} (t : Sym G n) (h : symClass t = i)
    (hr : Finsupp.single t 1 ∈ (relBC false : Submodule ℤ (FreeSym G n))) : bk t h = 0 := by
  unfold bk
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, embed_single]
  exact hr

theorem bk_sub_sub {i : Quot (ClsRel (G := G))} (t t₁ t₂ : Sym G n) (h : symClass t = i) (h₁ : symClass t₁ = i)
    (h₂ : symClass t₂ = i)
    (hr : Finsupp.single t 1 - Finsupp.single t₁ 1 - Finsupp.single t₂ 1 ∈
      (relBC false : Submodule ℤ (FreeSym G n))) : bk t h - bk t₁ h₁ - bk t₂ h₂ = 0 := by
  unfold bk
  rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    map_sub, map_sub, embed_single, embed_single, embed_single]
  exact hr

theorem relCore_le_relBC : (relCore false : Submodule ℤ (FreeSym G n)) ≤ relBC false := le_sup_left
theorem relC_le_relBC : (relC : Submodule ℤ (FreeSym G n)) ≤ relBC false := le_sup_right

/-! ## The subgroup `H̄ = {x ∈ H | b₁ x = b₂ x}` (needed for `Rel.b2`) -/

theorem IsChr.map_one' {H : Subgroup G} {b : G → Circle} (hb : IsChr H b) : b 1 = 1 := by
  simpa using hb.hom.map_one

theorem IsChr.map_inv' {H : Subgroup G} {b : G → Circle} (hb : IsChr H b) {x : G} (hx : x ∈ H) :
    b x⁻¹ = (b x)⁻¹ := by
  simpa using hb.hom.map_inv ⟨x, hx⟩

/-- `H̄ = {x ∈ H | b₁ x = b₂ x}` as a subgroup of `G`. -/
def eqSubL (H : Subgroup G) (b₁ b₂ : G → Circle) (h₁ : IsChr H b₁) (h₂ : IsChr H b₂) : Subgroup G where
  carrier := {x | x ∈ H ∧ b₁ x = b₂ x}
  mul_mem' := fun {x y} hx hy => ⟨H.mul_mem hx.1 hy.1, by
    rw [h₁.2 x hx.1 y hy.1, h₂.2 x hx.1 y hy.1, hx.2, hy.2]⟩
  one_mem' := ⟨H.one_mem, by rw [h₁.map_one', h₂.map_one']⟩
  inv_mem' := fun {x} hx => ⟨H.inv_mem hx.1, by rw [h₁.map_inv' hx.1, h₂.map_inv' hx.1, hx.2]⟩

/-! ## `G`: from `B_n(H)` to the block -/

section

variable {H Y : Subgroup G} (hHY : H ≤ Y) (hY : Y ≤ Subgroup.centralizer (H : Set G)) (hbot : H ≠ ⊥)

theorem symClass_symOfPad (β : BnGen H n) : symClass (symOfPad H Y hHY hY hbot β) = clsOf H Y := rfl

/-- `G` on a generator: `β ↦ [(H, Y, strip β)]`. -/
noncomputable def Gsym (β : BnGen H n) : Blk n (clsOf H Y) :=
  bk (symOfPad H Y hHY hY hbot β) (symClass_symOfPad hHY hY hbot β)

/-- **`G`** (inverse of (5.4)): strip the zeros. -/
noncomputable def Gmap : BnFree H n →ₗ[ℤ] Blk n (clsOf H Y) :=
  Finsupp.linearCombination ℤ (Gsym hHY hY hbot)

theorem Gmap_single (β : BnGen H n) : Gmap hHY hY hbot (Finsupp.single β 1) = Gsym hHY hY hbot β := by
  simp [Gmap]


theorem strip_cons_ne (b : G → Circle) (rest : Multiset (G → Circle)) (hb : b ≠ 1) :
    strip (b ::ₘ rest) = b ::ₘ strip rest := by
  unfold strip; exact Multiset.filter_cons_of_pos _ hb

theorem strip_cons_one (rest : Multiset (G → Circle)) : strip ((1 : G → Circle) ::ₘ rest) = strip rest := by
  unfold strip; exact Multiset.filter_cons_of_neg _ (by simp)

theorem Gmap_relB : relB H n ≤ LinearMap.ker (Gmap hHY hY hbot) := by
  rw [relB, Submodule.span_le]
  intro x hx
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  cases hx with
  | V β b b' rest hβ hb hne =>
    rw [Gmap_single]
    have hne' : b' ≠ 1 := fun e => hne (by simpa [e] using hb)
    refine bk_zero _ _ ?_
    refine relCore_le_relBC (Rel.V (symOfPad H Y hHY hY hbot β) b b' (strip rest) ?_ hb).mem
    rw [symOfPad_β, hβ, strip_cons_ne _ _ hne, strip_cons_ne _ _ hne']
  | D β β' b rest hβ hβ' hne =>
    rw [map_sub, Gmap_single, Gmap_single]
    refine sub_eq_zero.2 (bk_eq _ _ _ _ ?_)
    refine relCore_le_relBC (Rel.eq (symOfPad H Y hHY hY hbot β) (symOfPad H Y hHY hY hbot β') b (strip rest) rfl rfl ?_ ?_).mem
    · rw [symOfPad_β, hβ, strip_cons_ne _ _ hne, strip_cons_ne _ _ hne]
    · rw [symOfPad_β, hβ', strip_cons_one, strip_cons_ne _ _ hne]
  | B β β₁ β₂ b₁ b₂ rest hβ hβ₁ hβ₂ hne h1 h2 =>
    rw [map_sub, map_sub, Gmap_single, Gmap_single, Gmap_single]
    have hn₁ : b₁ * b₂⁻¹ ≠ 1 := fun e => hne (mul_inv_eq_one.mp e)
    have hn₂ : b₂ * b₁⁻¹ ≠ 1 := fun e => hne (mul_inv_eq_one.mp e).symm
    have c₁ : IsChr H b₁ := β.2.2.1 b₁ (by rw [hβ]; simp)
    have c₂ : IsChr H b₂ := β.2.2.1 b₂ (by rw [hβ]; simp)
    refine bk_sub_sub _ _ _ _ _ _ ?_
    have hB2 : B2Ctx (symOfPad H Y hHY hY hbot β) (symOfPad H Y hHY hY hbot β₁) (symOfPad H Y hHY hY hbot β₂)
        b₁ b₂ (strip rest) (eqSubL H b₁ b₂ c₁ c₂) :=
      { hne := hne
        hs := by rw [symOfPad_β, hβ, strip_cons_ne _ _ h1, strip_cons_ne _ _ h2]
        hH₁ := rfl
        hY₁ := rfl
        hs₁ := by rw [symOfPad_β, hβ₁, strip_cons_ne _ _ hn₁, strip_cons_ne _ _ h2]
        hH₂ := rfl
        hY₂ := rfl
        hs₂ := by rw [symOfPad_β, hβ₂, strip_cons_ne _ _ h1, strip_cons_ne _ _ hn₂]
        hHb := fun x => Iff.rfl }
    have hmem := relCore_le_relBC (Rel.b2 (θ := false) hB2).mem
    rwa [theta_false, sub_zero] at hmem

theorem Gmap_relCHY : relCHY H Y n ≤ LinearMap.ker (Gmap hHY hY hbot) := by
  rw [relCHY, Submodule.span_le]
  rintro _ ⟨g, β, β', hgH, hgY, hβ, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Gmap_single, Gmap_single, sub_eq_zero]
  have hs : symOfPad H Y hHY hY hbot β' = (symOfPad H Y hHY hY hbot β).conj g := by
    ext1
    · exact hgH.symm
    · exact hgY.symm
    · show strip β'.1 = (strip β.1).map (cF g)
      rw [hβ, strip_map_cF]
  refine bk_eq _ _ _ _ ?_
  rw [hs]
  exact relC_le_relBC (relC_mem g _)

end

end SNFCert.Roadmap.Thm52
