import Mathlib
import SNFCert.Roadmap.Lemma51Def

/-!
# Lemma 5.1, milestone M2: the map `F : BC′ → B_n(H)/(C_{(H,Y)})` (paper (5.4)) on the free group of symbols

`Fmap H Y : FreeSym G n →ₗ BnQuot H Y n` sends a symbol `s` whose class is `[H, Y]` to the class of the padded tuple of the
conjugate `s^g` with `(s^g).H = H`, `(s^g).Y = Y`; it sends the other symbols to `0`.  This file proves that the choice of `g`
does not matter (the relation `(C_{(H,Y)})`), which is the first claim in the proof of Lemma 5.1.
-/

namespace SNFCert.Roadmap.Thm52

open scoped Classical

variable {G : Type*} [Group G] {n : ℕ}

/-! ## Algebra of conjugation -/

theorem cSub_one (K : Subgroup G) : cSub 1 K = K := Subgroup.ext fun x => by simp [mem_cSub]

theorem cSub_cSub (h g : G) (K : Subgroup G) : cSub h (cSub g K) = cSub (h * g) K :=
  Subgroup.ext fun x => by simp [mem_cSub, mul_assoc]

theorem cF_cF (h g : G) (b : G → Circle) : cF h (cF g b) = cF (h * g) b := by
  funext x; simp [cF_apply, mul_assoc]

theorem Sym.conj_conj (g h : G) (s : Sym G n) : (s.conj g).conj h = s.conj (h * g) := by
  ext1
  · exact cSub_cSub h g s.H
  · exact cSub_cSub h g s.Y
  · show (s.β.map (cF g)).map (cF h) = s.β.map (cF (h * g))
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun b _ => cF_cF h g b

theorem Sym.conj_one (s : Sym G n) : s.conj 1 = s := by
  ext1
  · exact cSub_one s.H
  · exact cSub_one s.Y
  · show s.β.map (cF 1) = s.β
    have h : ∀ b ∈ s.β, cF (1 : G) b = b := fun b _ => funext fun x => by simp [cF_apply]
    rw [Multiset.map_congr rfl h, Multiset.map_id']

/-! ## Symbols of the class `[H, Y]` -/

/-- `g` conjugates `(s.H, s.Y)` to `(H, Y)`. -/
def Cj (H Y : Subgroup G) (s : Sym G n) (g : G) : Prop := cSub g s.H = H ∧ cSub g s.Y = Y

/-- `s` belongs to the class `[H, Y]` of its pair `(H, Y)`. -/
def InCls (H Y : Subgroup G) (s : Sym G n) : Prop := ∃ g, Cj H Y s g

theorem Cj.conj_H {H Y : Subgroup G} {s : Sym G n} {g : G} (h : Cj H Y s g) : (s.conj g).H = H := h.1
theorem Cj.conj_Y {H Y : Subgroup G} {s : Sym G n} {g : G} (h : Cj H Y s g) : (s.conj g).Y = Y := h.2

/-- Conjugating a symbol of the class: `g' * g⁻¹`... precisely, `g` works for `s` iff `g * g'⁻¹` works for `s.conj g'`. -/
theorem Cj.conj {H Y : Subgroup G} {s : Sym G n} {g : G} (h : Cj H Y s g) (g' : G) :
    Cj H Y (s.conj g') (g * g'⁻¹) := by
  refine ⟨?_, ?_⟩
  · show cSub (g * g'⁻¹) (cSub g' s.H) = H
    rw [cSub_cSub]; simpa using h.1
  · show cSub (g * g'⁻¹) (cSub g' s.Y) = Y
    rw [cSub_cSub]; simpa using h.2

theorem inCls_conj {H Y : Subgroup G} {s : Sym G n} (g' : G) : InCls H Y (s.conj g') ↔ InCls H Y s := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g * g', ?_, ?_⟩
    · have := hg.1; show cSub (g * g') s.H = H; rw [← cSub_cSub]; exact this
    · have := hg.2; show cSub (g * g') s.Y = Y; rw [← cSub_cSub]; exact this
  · rintro ⟨g, hg⟩; exact ⟨_, hg.conj g'⟩

theorem inCls_of_eq {H Y : Subgroup G} {s s' : Sym G n} (hH : s'.H = s.H) (hY : s'.Y = s.Y) :
    InCls H Y s' ↔ InCls H Y s := by
  constructor
  · rintro ⟨g, h1, h2⟩; exact ⟨g, by rw [← hH]; exact h1, by rw [← hY]; exact h2⟩
  · rintro ⟨g, h1, h2⟩; exact ⟨g, by rw [hH]; exact h1, by rw [hY]; exact h2⟩

/-! ## The element of `B_n(H)/(C_{(H,Y)})` attached to a padded symbol -/

/-- The class of the padded tuple of a symbol `t` with `t.H = H`. -/
noncomputable def eP (H Y : Subgroup G) (t : Sym G n) (h : t.H = H) : BnQuot H Y n :=
  Submodule.Quotient.mk (Finsupp.single ⟨padOf t, padOf_ok t h⟩ 1)

theorem eP_congr {H Y : Subgroup G} {t t' : Sym G n} (e : t = t') (h : t.H = H) (h' : t'.H = H) :
    eP H Y t h = eP H Y t' h' := by subst e; rfl

/-- The relation `(C_{(H,Y)})` acting on a padded symbol. -/
theorem eP_conj_stab {H Y : Subgroup G} (t : Sym G n) (h : t.H = H) (g : G)
    (hgH : cSub g H = H) (hgY : cSub g Y = Y) :
    eP H Y t h = eP H Y (t.conj g) (by show cSub g t.H = H; rw [h]; exact hgH) := by
  unfold eP
  rw [Submodule.Quotient.eq]
  refine Submodule.mem_sup_right (relCHY_mem hgH hgY ?_)
  show padOf (t.conj g) = (padOf t).map (cF g)
  exact padOf_conj g t

/-- **Independence of `g`** (first claim in the proof of Lemma 5.1). -/
theorem eP_indep {H Y : Subgroup G} (s : Sym G n) {g g' : G} (hg : Cj H Y s g) (hg' : Cj H Y s g') :
    eP H Y (s.conj g) hg.1 = eP H Y (s.conj g') hg'.1 := by
  have hH : cSub (g' * g⁻¹) H = H := by
    conv_lhs => rw [← hg.1]
    rw [cSub_cSub]; simpa using hg'.1
  have hY : cSub (g' * g⁻¹) Y = Y := by
    conv_lhs => rw [← hg.2]
    rw [cSub_cSub]; simpa using hg'.2
  rw [eP_conj_stab (s.conj g) hg.1 (g' * g⁻¹) hH hY]
  exact eP_congr (by rw [Sym.conj_conj]; simp) _ _

/-! ## The linear map `F` -/

/-- `F` on a single symbol. -/
noncomputable def Fsym (H Y : Subgroup G) (s : Sym G n) : BnQuot H Y n :=
  if h : InCls H Y s then eP H Y (s.conj h.choose) h.choose_spec.1 else 0

theorem Fsym_of {H Y : Subgroup G} {s : Sym G n} {g : G} (hg : Cj H Y s g) :
    Fsym H Y s = eP H Y (s.conj g) hg.1 := by
  have h : InCls H Y s := ⟨g, hg⟩
  unfold Fsym
  rw [dite_cond_eq_true (eq_true h)]
  exact eP_indep s h.choose_spec hg

theorem Fsym_of_not {H Y : Subgroup G} {s : Sym G n} (h : ¬ InCls H Y s) : Fsym H Y s = 0 := by
  unfold Fsym; rw [dite_cond_eq_false (eq_false h)]

/-- **`F`** (paper (5.4)), linear on the free abelian group of symbols. -/
noncomputable def Fmap (H Y : Subgroup G) : FreeSym G n →ₗ[ℤ] BnQuot H Y n :=
  Finsupp.linearCombination ℤ (Fsym H Y)

theorem Fmap_single {H Y : Subgroup G} (s : Sym G n) : Fmap H Y (Finsupp.single s 1) = Fsym H Y s := by
  simp [Fmap]


/-! ## `F` respects the relations -/

theorem cF_mul (g : G) (b c : G → Circle) : cF g (b * c) = cF g b * cF g c := by funext x; rfl

theorem cF_inv (g : G) (b : G → Circle) : cF g b⁻¹ = (cF g b)⁻¹ := by funext x; rfl

theorem padOf_conj_cons (g : G) (t : Sym G n) (b c : G → Circle) (rest : Multiset (G → Circle))
    (h : t.β = b ::ₘ c ::ₘ rest) :
    padOf (t.conj g) = cF g b ::ₘ cF g c ::ₘ (Multiset.replicate (n - Multiset.card t.β) 1 + rest.map (cF g)) := by
  show Multiset.replicate (n - Multiset.card (t.β.map (cF g))) 1 + t.β.map (cF g) = _
  rw [Multiset.card_map, h]
  simp [Multiset.add_cons]

theorem eP_eq_zero {H Y : Subgroup G} (t : Sym G n) (h : t.H = H)
    (hr : (Finsupp.single (⟨padOf t, padOf_ok t h⟩ : BnGen H n) 1 : BnFree H n) ∈ relB H n) :
    eP H Y t h = 0 := by
  unfold eP
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_sup_left hr

theorem eP_sub_eq_zero {H Y : Subgroup G} (t t' : Sym G n) (h : t.H = H) (h' : t'.H = H)
    (hr : (Finsupp.single (⟨padOf t, padOf_ok t h⟩ : BnGen H n) 1 - Finsupp.single ⟨padOf t', padOf_ok t' h'⟩ 1 :
      BnFree H n) ∈ relB H n) : eP H Y t h = eP H Y t' h' := by
  unfold eP
  rw [Submodule.Quotient.eq]
  exact Submodule.mem_sup_left hr

theorem eP_sub_sub_eq {H Y : Subgroup G} (t t₁ t₂ : Sym G n) (h : t.H = H) (h₁ : t₁.H = H) (h₂ : t₂.H = H)
    (hr : (Finsupp.single (⟨padOf t, padOf_ok t h⟩ : BnGen H n) 1 - Finsupp.single ⟨padOf t₁, padOf_ok t₁ h₁⟩ 1 -
      Finsupp.single ⟨padOf t₂, padOf_ok t₂ h₂⟩ 1 : BnFree H n) ∈ relB H n) :
    eP H Y t h - eP H Y t₁ h₁ - eP H Y t₂ h₂ = 0 := by
  unfold eP
  rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_sup_left hr

theorem Fmap_relCore (H Y : Subgroup G) : (relCore false : Submodule ℤ (FreeSym G n)) ≤ LinearMap.ker (Fmap H Y) := by
  rw [relCore, Submodule.span_le]
  intro x hx
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  cases hx with
  | V s b b' rest hs hb =>
    rw [Fmap_single]
    by_cases hc : InCls H Y s
    · obtain ⟨g, hg⟩ := hc
      rw [Fsym_of hg]
      refine eP_eq_zero _ _ ?_
      refine (RelB.V _ (cF g b) (cF g b') (Multiset.replicate (n - Multiset.card s.β) 1 + rest.map (cF g))
        (padOf_conj_cons g s b b' rest hs) ?_ ?_).mem
      · rw [← cF_mul, hb]; rfl
      · intro e
        exact s.ne_one b (by rw [hs]; simp) (cF_inj g (by rw [e]; rfl))
    · exact Fsym_of_not hc
  | eq s s' b rest hH hY hs hs' =>
    rw [map_sub, Fmap_single, Fmap_single]
    by_cases hc : InCls H Y s
    · obtain ⟨g, hg⟩ := hc
      have hg' : Cj H Y s' g := ⟨by rw [hH]; exact hg.1, by rw [hY]; exact hg.2⟩
      rw [Fsym_of hg, Fsym_of hg', sub_eq_zero]
      refine eP_sub_eq_zero _ _ _ _ ?_
      refine (RelB.D _ _ (cF g b) (Multiset.replicate (n - Multiset.card s.β) 1 + rest.map (cF g))
        (padOf_conj_cons g s b b rest hs) ?_ ?_).mem
      · have hcard : n - Multiset.card s'.β = (n - Multiset.card s.β) + 1 := by
          have := s.card_le
          rw [hs] at this ⊢
          rw [hs']
          simp only [Multiset.card_cons] at this ⊢
          omega
        show Multiset.replicate (n - Multiset.card (s'.β.map (cF g))) 1 + s'.β.map (cF g) = _
        rw [Multiset.card_map, hcard, hs', Multiset.replicate_succ]
        simp [Multiset.add_cons, Multiset.cons_add]
        exact Multiset.cons_swap _ _ _
      · intro e
        exact s.ne_one b (by rw [hs]; simp) (cF_inj g (by rw [e]; rfl))
    · have hc' : ¬ InCls H Y s' := fun h => hc ((inCls_of_eq hH hY).1 h)
      rw [Fsym_of_not hc, Fsym_of_not hc', sub_zero]
  | b2 h =>
    rename_i s s₁ s₂ b₁ b₂ rest Hb
    rw [theta_false, sub_zero, map_sub, map_sub, Fmap_single, Fmap_single, Fmap_single]
    by_cases hc : InCls H Y s
    · obtain ⟨g, hg⟩ := hc
      have hg₁ : Cj H Y s₁ g := ⟨by rw [h.hH₁]; exact hg.1, by rw [h.hY₁]; exact hg.2⟩
      have hg₂ : Cj H Y s₂ g := ⟨by rw [h.hH₂]; exact hg.1, by rw [h.hY₂]; exact hg.2⟩
      rw [Fsym_of hg, Fsym_of hg₁, Fsym_of hg₂]
      have hc1 : Multiset.card s₁.β = Multiset.card s.β := by rw [h.hs, h.hs₁]; simp
      have hc2 : Multiset.card s₂.β = Multiset.card s.β := by rw [h.hs, h.hs₂]; simp
      refine eP_sub_sub_eq _ _ _ _ _ _ ?_
      refine (RelB.B _ _ _ (cF g b₁) (cF g b₂) (Multiset.replicate (n - Multiset.card s.β) 1 + rest.map (cF g))
        (padOf_conj_cons g s b₁ b₂ rest h.hs) ?_ ?_ ?_ ?_ ?_).mem
      · show padOf (s₁.conj g) = _
        rw [padOf_conj_cons g s₁ _ b₂ rest h.hs₁, hc1, cF_mul, cF_inv]
      · show padOf (s₂.conj g) = _
        rw [padOf_conj_cons g s₂ b₁ _ rest h.hs₂, hc2, cF_mul, cF_inv]
      · intro e; exact h.hne (cF_inj g e)
      · intro e; exact s.ne_one b₁ h.mem_b₁ (cF_inj g (by rw [e]; rfl))
      · intro e; exact s.ne_one b₂ h.mem_b₂ (cF_inj g (by rw [e]; rfl))
    · have hc1 : ¬ InCls H Y s₁ := fun h' => hc ((inCls_of_eq h.hH₁ h.hY₁).1 h')
      have hc2 : ¬ InCls H Y s₂ := fun h' => hc ((inCls_of_eq h.hH₂ h.hY₂).1 h')
      rw [Fsym_of_not hc, Fsym_of_not hc1, Fsym_of_not hc2]; simp

theorem Fmap_relC (H Y : Subgroup G) : (relC : Submodule ℤ (FreeSym G n)) ≤ LinearMap.ker (Fmap H Y) := by
  rw [relC, Submodule.span_le]
  rintro _ ⟨g', s, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Fmap_single, Fmap_single]
  by_cases hc : InCls H Y s
  · obtain ⟨g, hg⟩ := hc
    rw [Fsym_of hg, Fsym_of (hg.conj g'), sub_eq_zero]
    exact eP_congr (by rw [Sym.conj_conj]; simp) _ _
  · have hc' : ¬ InCls H Y (s.conj g') := fun h => hc ((inCls_conj g').1 h)
    rw [Fsym_of_not hc, Fsym_of_not hc', sub_zero]

/-- **`F` kills the relations of `BC′`** (second claim in the proof of Lemma 5.1: (5.4) respects (C), (V), (B2′)). -/
theorem Fmap_relBC (H Y : Subgroup G) :
    (relBC false : Submodule ℤ (FreeSym G n)) ≤ LinearMap.ker (Fmap H Y) :=
  sup_le (Fmap_relCore H Y) (Fmap_relC H Y)

end SNFCert.Roadmap.Thm52
