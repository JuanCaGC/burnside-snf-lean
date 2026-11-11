import Mathlib
import SNFCert.Roadmap.Thm52Sym
import SNFCert.Roadmap.LemmaB

/-!
# R7 — Theorem 5.2, part 2: the relations (V), (4.1), (4.2)/(B2′), compatibility of `Ψ`, `Φ`, and `BC ≃ BC′`
(roadmap items **L5, L7, L8, L9**, *without the conjugation relation (C)* — see `Thm52Conj.lean` for (C)).

`Rel true`  = the relations defining `BC_n(G)` (paper §4: (V), (4.1), (4.2) with the correction term `Θ₂`);
`Rel false` = the relations of `BC′_n(G)` (paper §5.4: (V), (4.1), (B2′) with **no** `Θ₂` term).

Main results (all PROVED, see the axioms at the end):
* `Psi_maps_rel : (relCore true).map Psi ≤ relCore false`   (L7)
* `Phi_maps_rel : (relCore false).map Phi ≤ relCore true`   (L8, uses Lemma 2.1 = `lemma_2_1'`)
* `theorem52_core : FreeSym G n ⧸ relCore true ≃ₗ[ℤ] FreeSym G n ⧸ relCore false`  (L9)
-/

open Finset IncidenceAlgebra

namespace SNFCert.Roadmap.Thm52

open scoped Classical

variable {G : Type*} [Group G] {n : ℕ}

theorem res_one (K : Subgroup G) : res K (1 : G → Circle) = 1 := by
  funext g; simp [res_apply]

/-! ## The relations -/

/-- **REVIEW:** the correction term of relation (4.2).  With `δ = b₁ - b₂` and `H̄ = ker δ ∩ H` (given by `Hb`):
for `θ = true` it is `0` if some `c ∈ β` lies in `⟨δ⟩` (i.e. `c = δ^m`), and the symbol `(H̄, Y, β|_{H̄})` otherwise
(`rF s Hb`, which is `0` when `β|_{H̄}` has a zero entry — by Lemma B, `LemmaB.lemmaB`, this never happens in the "otherwise" branch;
that consequence is used inside the proofs of `Thm52Rel`/`RelBridgeB2` and is not a separate named lemma); for `θ = false` (relation (B2′) of `BC′`) there is no correction term. -/
noncomputable def theta (θ : Bool) (s : Sym G n) (δ : G → Circle) (Hb : Subgroup G) : FreeSym G n :=
  if θ then (if ∃ c ∈ s.β, ∃ m : ℤ, c = δ ^ m then 0 else rF s Hb) else 0

/-- **REVIEW:** the data of one instance of relation (4.2): `β = (b₁, b₂, rest)` with `b₁ ≠ b₂`,
`β₁ = (b₁ - b₂, b₂, rest)`, `β₂ = (b₁, b₂ - b₁, rest)` (same `H`, `Y`), and `Hb = H̄ = {x ∈ H | b₁(x) = b₂(x)} = ker(b₁ - b₂)`. -/
structure B2Ctx (s s₁ s₂ : Sym G n) (b₁ b₂ : G → Circle) (rest : Multiset (G → Circle))
    (Hb : Subgroup G) : Prop where
  hne : b₁ ≠ b₂
  hs : s.β = b₁ ::ₘ b₂ ::ₘ rest
  hH₁ : s₁.H = s.H
  hY₁ : s₁.Y = s.Y
  hs₁ : s₁.β = (b₁ * b₂⁻¹) ::ₘ b₂ ::ₘ rest
  hH₂ : s₂.H = s.H
  hY₂ : s₂.Y = s.Y
  hs₂ : s₂.β = b₁ ::ₘ (b₂ * b₁⁻¹) ::ₘ rest
  hHb : ∀ x, x ∈ Hb ↔ x ∈ s.H ∧ b₁ x = b₂ x

/-- **REVIEW:** generators of the relation submodule (without (C)): positions are the entries of the multiset
decomposition.  (V): `s = 0` when two entries multiply to `1`.  (4.1): two equal entries can be merged.
(4.2): `s = s₁ + s₂ + Θ₂` (`θ = true`, relation of `BC`) resp. `s = s₁ + s₂` (`θ = false`, relation (B2′) of `BC′`),
stated as `s - s₁ - s₂ - Θ = 0`. -/
inductive Rel (θ : Bool) : FreeSym G n → Prop
  | V (s : Sym G n) (b b' : G → Circle) (rest : Multiset (G → Circle))
      (hs : s.β = b ::ₘ b' ::ₘ rest) (hb : b * b' = 1) : Rel θ (Finsupp.single s 1)
  | eq (s s' : Sym G n) (b : G → Circle) (rest : Multiset (G → Circle))
      (hH : s'.H = s.H) (hY : s'.Y = s.Y) (hs : s.β = b ::ₘ b ::ₘ rest) (hs' : s'.β = b ::ₘ rest) :
      Rel θ (Finsupp.single s 1 - Finsupp.single s' 1)
  | b2 {s s₁ s₂ : Sym G n} {b₁ b₂ : G → Circle} {rest : Multiset (G → Circle)} {Hb : Subgroup G}
      (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb) :
      Rel θ (Finsupp.single s 1 - Finsupp.single s₁ 1 - Finsupp.single s₂ 1 - theta θ s (b₁ * b₂⁻¹) Hb)

/-- The relation lattice (without (C)): `BC_n(G)` is `FreeSym ⧸ relCore true` (plus (C)), `BC′_n(G)` is
`FreeSym ⧸ relCore false` (plus (C)). -/
noncomputable def relCore (θ : Bool) : Submodule ℤ (FreeSym G n) := Submodule.span ℤ {x | Rel θ x}

theorem Rel.mem {θ : Bool} {x : FreeSym G n} (h : Rel θ x) : x ∈ relCore θ := Submodule.subset_span h

/-! ## Elementary facts -/

theorem zf_iff {s : Sym G n} {c₁ c₂ : G → Circle} {rest : Multiset (G → Circle)}
    (hs : s.β = c₁ ::ₘ c₂ ::ₘ rest) (K : Subgroup G) :
    ZF s K ↔ res K c₁ ≠ 1 ∧ res K c₂ ≠ 1 ∧ ∀ c ∈ rest, res K c ≠ 1 := by
  simp [ZF, hs]

theorem rF_inf_eq_zero {s : Sym G n} {K : Subgroup G} (L : Subgroup G) (hz : ¬ ZF s K) :
    rF s (K ⊓ L) = 0 :=
  rF_eq_zero_of_not_zf fun h => hz (h.anti inf_le_left)

/-- If two entries of `β` have restrictions to `K` multiplying to `1`, then `(K, Y, β|_K)` is `0` in `BC` and `BC′`. -/
theorem rF_mem_V {θ : Bool} {s : Sym G n} {b b' : G → Circle} {rest : Multiset (G → Circle)}
    (hs : s.β = b ::ₘ b' ::ₘ rest) (K : Subgroup G) (hK : res K b * res K b' = 1) :
    rF s K ∈ relCore θ := by
  unfold rF
  split_ifs with h
  · refine (Rel.V _ (res K b) (res K b') (rest.map (res K)) ?_ hK).mem
    show s.β.map (res K) = _
    rw [hs]; simp
  · exact zero_mem _

theorem rF_sub_mem_eq {θ : Bool} {s s' : Sym G n} {b : G → Circle} {rest : Multiset (G → Circle)}
    (hH : s'.H = s.H) (hY : s'.Y = s.Y) (hs : s.β = b ::ₘ b ::ₘ rest) (hs' : s'.β = b ::ₘ rest)
    (K : Subgroup G) : rF s K - rF s' K ∈ relCore θ := by
  have hzf : ZF s K ↔ ZF s' K := by simp [ZF, hs, hs']
  by_cases h : K ≤ s.H ∧ ZF s K
  · have h' : K ≤ s'.H ∧ ZF s' K := ⟨by rw [hH]; exact h.1, hzf.1 h.2⟩
    rw [rF, dif_pos h, rF, dif_pos h']
    refine (Rel.eq (s.restr K h.1 h.2) (s'.restr K h'.1 h'.2) (res K b) (rest.map (res K)) ?_ hY ?_ ?_).mem
    · rfl
    · show s.β.map (res K) = _
      rw [hs]; simp
    · show s'.β.map (res K) = _
      rw [hs']; simp
  · have h' : ¬ (K ≤ s'.H ∧ ZF s' K) := fun h' => h ⟨by rw [← hH]; exact h'.1, hzf.2 h'.2⟩
    rw [rF, dif_neg h, rF, dif_neg h', sub_zero]
    exact zero_mem _

theorem theta_true_eq (s : Sym G n) (δ : G → Circle) (Hb : Subgroup G) (hδ : ∀ x ∈ Hb, δ x = 1) :
    theta true s δ Hb = rF s Hb := by
  unfold theta
  simp only [if_true]
  split_ifs with hex
  · obtain ⟨c, hc, m, rfl⟩ := hex
    symm
    refine rF_eq_zero_of_not_zf fun hz => hz _ hc ?_
    funext x
    by_cases hx : x ∈ Hb
    · rw [res_of_mem hx, fun_zpow_apply, hδ x hx, one_zpow]; rfl
    · exact res_of_not_mem hx
  · rfl

theorem theta_false (s : Sym G n) (δ : G → Circle) (Hb : Subgroup G) : theta false s δ Hb = 0 := by
  simp [theta]

namespace B2Ctx

variable {s s₁ s₂ : Sym G n} {b₁ b₂ : G → Circle} {rest : Multiset (G → Circle)} {Hb : Subgroup G}

theorem mem_b₁ (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb) : b₁ ∈ s.β := by rw [h.hs]; simp
theorem mem_b₂ (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb) : b₂ ∈ s.β := by rw [h.hs]; simp

theorem Hb_le (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb) : Hb ≤ s.H := fun x hx => ((h.hHb x).1 hx).1

/-- `H̄ ≠ H` (this is where `b₁ ≠ b₂` is used). -/
theorem not_le (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb) : ¬ s.H ≤ Hb := by
  intro hle
  apply h.hne
  funext x
  by_cases hx : x ∈ s.H
  · exact ((h.hHb x).1 (hle hx)).2
  · rw [(s.isChr b₁ h.mem_b₁).1 x hx, (s.isChr b₂ h.mem_b₂).1 x hx]

theorem le_iff (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb) {K : Subgroup G} (hK : K ≤ s.H) :
    K ≤ Hb ↔ res K b₁ = res K b₂ := by
  constructor
  · intro hle; funext x
    by_cases hx : x ∈ K
    · rw [res_of_mem hx, res_of_mem hx]; exact ((h.hHb x).1 (hle hx)).2
    · rw [res_of_not_mem hx, res_of_not_mem hx]
  · intro heq x hx
    rw [h.hHb]
    refine ⟨hK hx, ?_⟩
    have := congrFun heq x
    rwa [res_of_mem hx, res_of_mem hx] at this

theorem res_delta (K : Subgroup G) : res K (b₁ * b₂⁻¹) = res K b₁ * (res K b₂)⁻¹ := by
  rw [res_mul, res_inv]

theorem rF₁_zero (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb) {K : Subgroup G} (hK : K ≤ s.H) (hKb : K ≤ Hb) :
    rF s₁ K = 0 := by
  refine rF_eq_zero_of_not_zf fun hz => ?_
  have := ((zf_iff h.hs₁ K).1 hz).1
  rw [res_delta, ((h.le_iff hK).1 hKb), mul_inv_cancel] at this
  exact this rfl

theorem rF₂_zero (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb) {K : Subgroup G} (hK : K ≤ s.H) (hKb : K ≤ Hb) :
    rF s₂ K = 0 := by
  refine rF_eq_zero_of_not_zf fun hz => ?_
  have := ((zf_iff h.hs₂ K).1 hz).2.1
  rw [res_mul, res_inv, ((h.le_iff hK).1 hKb), mul_inv_cancel] at this
  exact this rfl

/-- The (4.2)-data restricts to `K ≤ H` (when all three restrictions are genuine symbols and `K ⊄ H̄`). -/
theorem restr (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb) {K : Subgroup G} (hK : K ≤ s.H)
    (hz : ZF s K) (hz₁ : ZF s₁ K) (hz₂ : ZF s₂ K) (hKb : ¬ K ≤ Hb) :
    B2Ctx (s.restr K hK hz) (s₁.restr K (by rw [h.hH₁]; exact hK) hz₁)
      (s₂.restr K (by rw [h.hH₂]; exact hK) hz₂) (res K b₁) (res K b₂) (rest.map (res K)) (K ⊓ Hb) where
  hne := fun e => hKb ((h.le_iff hK).2 e)
  hs := by show s.β.map (res K) = _; rw [h.hs]; simp
  hH₁ := rfl
  hY₁ := h.hY₁
  hs₁ := by
    show s₁.β.map (res K) = _
    rw [h.hs₁]; simp [res_mul, res_inv]
  hH₂ := rfl
  hY₂ := h.hY₂
  hs₂ := by
    show s₂.β.map (res K) = _
    rw [h.hs₂]; simp [res_mul, res_inv]
  hHb := fun x => by
    show x ∈ K ⊓ Hb ↔ x ∈ K ∧ res K b₁ x = res K b₂ x
    rw [Subgroup.mem_inf, h.hHb]
    constructor
    · rintro ⟨hx, -, hx2⟩; exact ⟨hx, by rwa [res_of_mem hx, res_of_mem hx]⟩
    · rintro ⟨hx, hx2⟩
      exact ⟨hx, hK hx, by rwa [res_of_mem hx, res_of_mem hx] at hx2⟩

/-- **The key local computation** (this is the case analysis of the proof of Theorem 5.2 in the paper, made explicit):
for `K ≤ H` with `K ⊄ H̄`, the combination `(K,Y,β|_K) - (K,Y,β₁|_K) - (K,Y,β₂|_K) - [Θ₂ restricted to K]` lies in
the relation lattice, where `[Θ₂ restricted to K] = (K ∩ H̄, Y, β|_{K∩H̄})` if `θ = true` and `0` if `θ = false`.

Cases: (a) some other entry of `β|_K` is trivial: all four terms are `0`; (b) `b₁|_K, b₂|_K` nontrivial: this is relation
(4.2) for the restricted symbol; (c) `b₁|_K` trivial: only `β₁|_K` survives, and it contains `δ|_K = b₂|_K⁻¹` and `b₂|_K`, so
it is killed by (V); (d) `b₂|_K` trivial: symmetric. (The paper's text only treats (b).) -/
theorem b2_term (θ : Bool) (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb) {K : Subgroup G} (hK : K ≤ s.H)
    (hKb : ¬ K ≤ Hb) :
    rF s K - rF s₁ K - rF s₂ K - (if θ then rF s (K ⊓ Hb) else 0) ∈ relCore θ := by
  have hne : res K b₁ ≠ res K b₂ := fun e => hKb ((h.le_iff hK).2 e)
  have hδ : res K b₁ * (res K b₂)⁻¹ ≠ 1 := fun e => hne (mul_inv_eq_one.1 e)
  by_cases hr : ∀ c ∈ rest, res K c ≠ 1
  · by_cases hX : res K b₁ = 1
    · -- (c)
      have hz : ¬ ZF s K := fun hz => ((zf_iff h.hs K).1 hz).1 hX
      have hz₂ : ¬ ZF s₂ K := fun hz => ((zf_iff h.hs₂ K).1 hz).1 hX
      have h1 : rF s K = 0 := rF_eq_zero_of_not_zf hz
      have h2 : rF s₂ K = 0 := rF_eq_zero_of_not_zf hz₂
      have h3 : rF s (K ⊓ Hb) = 0 := rF_inf_eq_zero _ hz
      have h4 : rF s₁ K ∈ relCore θ := by
        refine rF_mem_V h.hs₁ K ?_
        rw [res_delta, mul_assoc, inv_mul_cancel, mul_one]; exact hX
      have : rF s K - rF s₁ K - rF s₂ K - (if θ then rF s (K ⊓ Hb) else 0) = -rF s₁ K := by
        rw [h1, h2, h3]; split_ifs <;> simp
      rw [this]; exact neg_mem h4
    · by_cases hY : res K b₂ = 1
      · -- (d)
        have hz : ¬ ZF s K := fun hz => ((zf_iff h.hs K).1 hz).2.1 hY
        have hz₁ : ¬ ZF s₁ K := fun hz => ((zf_iff h.hs₁ K).1 hz).2.1 hY
        have h1 : rF s K = 0 := rF_eq_zero_of_not_zf hz
        have h2 : rF s₁ K = 0 := rF_eq_zero_of_not_zf hz₁
        have h3 : rF s (K ⊓ Hb) = 0 := rF_inf_eq_zero _ hz
        have h4 : rF s₂ K ∈ relCore θ := by
          refine rF_mem_V h.hs₂ K ?_
          rw [res_mul, res_inv, hY]; simp
        have : rF s K - rF s₁ K - rF s₂ K - (if θ then rF s (K ⊓ Hb) else 0) = -rF s₂ K := by
          rw [h1, h2, h3]; split_ifs <;> simp
        rw [this]; exact neg_mem h4
      · -- (b)
        have hz : ZF s K := (zf_iff h.hs K).2 ⟨hX, hY, hr⟩
        have hz₁ : ZF s₁ K := (zf_iff h.hs₁ K).2 ⟨by rwa [res_delta], hY, hr⟩
        have hz₂ : ZF s₂ K := (zf_iff h.hs₂ K).2 ⟨hX, by
          rw [res_mul, res_inv]; intro e; apply hδ
          have := mul_inv_eq_one.1 e
          rw [← this]; simp, hr⟩
        have hctx := h.restr hK hz hz₁ hz₂ hKb
        have hrel := (Rel.b2 (θ := θ) hctx).mem
        rw [← rF_eq_single hK hz, ← rF_eq_single (by rw [h.hH₁]; exact hK) hz₁,
          ← rF_eq_single (by rw [h.hH₂]; exact hK) hz₂] at hrel
        cases θ
        · simpa [theta_false] using hrel
        · have hth : theta true (s.restr K hK hz) (res K b₁ * (res K b₂)⁻¹) (K ⊓ Hb) = rF s (K ⊓ Hb) := by
            rw [theta_true_eq]
            · exact rF_restr hK hz inf_le_left
            · intro x hx
              rw [Subgroup.mem_inf, h.hHb] at hx
              have := hx.2.2
              rw [Pi.mul_apply, Pi.inv_apply, res_of_mem hx.1, res_of_mem hx.1, this]; simp
          rw [hth] at hrel
          simpa using hrel
  · -- (a)
    push_neg at hr
    obtain ⟨c, hc, hc1⟩ := hr
    have hz : ¬ ZF s K := fun hz => hz c (by rw [h.hs]; simp [hc]) hc1
    have hz₁ : ¬ ZF s₁ K := fun hz => ((zf_iff h.hs₁ K).1 hz).2.2 c hc hc1
    have hz₂ : ¬ ZF s₂ K := fun hz => ((zf_iff h.hs₂ K).1 hz).2.2 c hc hc1
    rw [rF_eq_zero_of_not_zf hz, rF_eq_zero_of_not_zf hz₁, rF_eq_zero_of_not_zf hz₂,
      rF_inf_eq_zero _ hz]
    simp [zero_mem]

end B2Ctx

/-! ## `Ψ` preserves the relations: `R_BC → R_BC′` -/

section Maps

variable [Fintype (Subgroup G)]

attribute [local instance] subgroupLFO

theorem Psi_rel {x : FreeSym G n} (hx : Rel true x) : Psi x ∈ relCore false := by
  cases hx with
  | V s b b' rest hs hb =>
    rw [Psi_single]
    refine sum_mem fun K _ => rF_mem_V hs K ?_
    rw [← res_mul, hb, res_one]
  | eq s s' b rest hH hY hs hs' =>
    rw [map_sub, Psi_single, Psi_single, hH, ← Finset.sum_sub_distrib]
    exact sum_mem fun K _ => rF_sub_mem_eq hH hY hs hs' K
  | b2 h =>
    rename_i s s₁ s₂ b₁ b₂ rest Hb
    have hth : theta true s (b₁ * b₂⁻¹) Hb = rF s Hb := by
      refine theta_true_eq _ _ _ fun x hx => ?_
      have := ((h.hHb x).1 hx).2
      rw [Pi.mul_apply, Pi.inv_apply, this]; simp
    rw [hth, map_sub, map_sub, map_sub, Psi_single, Psi_single, Psi_single, Psi_rF s h.Hb_le,
      h.hH₁, h.hH₂]
    have hsum : ∑ J ∈ univ.filter (· ≤ Hb), rF s J =
        ∑ K ∈ univ.filter (· ≤ s.H), (if K ≤ Hb then rF s K else 0) := by
      rw [← Finset.sum_filter]
      congr 1
      ext K
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hK => ⟨hK.trans h.Hb_le, hK⟩, fun hK => hK.2⟩
    rw [hsum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine sum_mem fun K hK => ?_
    have hK' : K ≤ s.H := by simpa using hK
    by_cases hKb : K ≤ Hb
    · rw [h.rF₁_zero hK' hKb, h.rF₂_zero hK' hKb, if_pos hKb]; simp
    · have := h.b2_term false hK' hKb
      rw [if_neg hKb]
      simpa using this

/-- **L7.** `Ψ` maps the relations of `BC` into those of `BC′`. -/
theorem Psi_maps_rel : (relCore true : Submodule ℤ (FreeSym G n)).map Psi ≤ relCore false := by
  rw [relCore, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact Psi_rel hx

/-! ## `Φ` preserves the relations: `R_BC′ → R_BC` (uses Lemma 2.1 = dual Weisner) -/

/-- Consequence of **Lemma 2.1** of the paper (in the form `lemma_2_1'`, ambient group `H`, `H′ = H̄ ⊊ H`):
`∑_{K ≤ H} μ(K,H) · f(K ∩ H̄) = 0` for every function `f` of subgroups. -/
theorem weisner_sum {H Hb : Subgroup G} (hne : ¬ H ≤ Hb) {M : Type*} [AddCommGroup M]
    (f : Subgroup G → M) : ∑ K ∈ univ.filter (· ≤ H), mu ℤ K H • f (K ⊓ Hb) = 0 := by
  have h1 : ∀ K : Subgroup G, mu ℤ K H • f (K ⊓ Hb) =
      ∑ J : Subgroup G, (if K ⊓ Hb = J then mu ℤ K H else 0) • f J := by
    intro K
    rw [Finset.sum_eq_single (K ⊓ Hb)]
    · simp
    · intro J _ hJ
      rw [if_neg (Ne.symm hJ), zero_smul]
    · intro h; exact absurd (mem_univ _) h
  rw [Finset.sum_congr rfl (fun K _ => h1 K), Finset.sum_comm]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [← Finset.sum_smul, lemma_2_1' G hne (H'' := J), zero_smul]

theorem Phi_rel {x : FreeSym G n} (hx : Rel false x) : Phi x ∈ relCore true := by
  cases hx with
  | V s b b' rest hs hb =>
    rw [Phi_single]
    refine sum_mem fun K _ => Submodule.smul_of_tower_mem _ _ (rF_mem_V hs K ?_)
    rw [← res_mul, hb, res_one]
  | eq s s' b rest hH hY hs hs' =>
    rw [map_sub, Phi_single, Phi_single, hH, ← Finset.sum_sub_distrib]
    refine sum_mem fun K _ => ?_
    rw [← smul_sub]
    exact Submodule.smul_of_tower_mem _ _ (rF_sub_mem_eq hH hY hs hs' K)
  | b2 h =>
    rename_i s s₁ s₂ b₁ b₂ rest Hb
    rw [theta_false, sub_zero, map_sub, map_sub, Phi_single, Phi_single, Phi_single, h.hH₁, h.hH₂,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hE : ∀ K ∈ univ.filter (· ≤ s.H),
        rF s K - rF s₁ K - rF s₂ K - rF s (K ⊓ Hb) ∈ relCore true := by
      intro K hK
      have hK' : K ≤ s.H := by simpa using hK
      by_cases hKb : K ≤ Hb
      · rw [h.rF₁_zero hK' hKb, h.rF₂_zero hK' hKb, inf_eq_left.2 hKb]; simp
      · simpa using h.b2_term true hK' hKb
    have hw := weisner_sum (f := fun J => rF s J) h.not_le
    have : ∑ K ∈ univ.filter (· ≤ s.H), (mu ℤ K s.H • rF s K - mu ℤ K s.H • rF s₁ K - mu ℤ K s.H • rF s₂ K) =
        ∑ K ∈ univ.filter (· ≤ s.H), mu ℤ K s.H • (rF s K - rF s₁ K - rF s₂ K - rF s (K ⊓ Hb)) +
          ∑ K ∈ univ.filter (· ≤ s.H), mu ℤ K s.H • rF s (K ⊓ Hb) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ => ?_
      simp only [smul_sub]
      abel
    rw [this, hw, add_zero]
    exact sum_mem fun K hK => Submodule.smul_of_tower_mem _ _ (hE K hK)

/-- **L8.** `Φ` maps the relations of `BC′` into those of `BC`. -/
theorem Phi_maps_rel : (relCore false : Submodule ℤ (FreeSym G n)).map Phi ≤ relCore true := by
  rw [relCore, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact Phi_rel hx

/-! ## Theorem 5.2 (first half), for the relations (V), (4.1), (4.2) -/

theorem map_Psi_relCore : (relCore true : Submodule ℤ (FreeSym G n)).map Psi = relCore false := by
  refine le_antisymm Psi_maps_rel fun y hy => ?_
  refine ⟨Phi y, Phi_maps_rel ⟨y, hy, rfl⟩, ?_⟩
  simpa using LinearMap.congr_fun (Psi_Phi (G := G) (n := n)) y

/-- **L9 (without (C)).**  `Ψ` induces an isomorphism `FreeSym ⧸ R_BC ≃ FreeSym ⧸ R_BC′` (with inverse induced by `Φ`),
where `R_BC`, `R_BC′` are the relations (V), (4.1), (4.2) resp. (V), (4.1), (B2′). -/
noncomputable def theorem52_core :
    (FreeSym G n ⧸ (relCore true : Submodule ℤ (FreeSym G n))) ≃ₗ[ℤ]
      (FreeSym G n ⧸ (relCore false : Submodule ℤ (FreeSym G n))) :=
  Submodule.Quotient.equiv _ _ PsiEquiv map_Psi_relCore

end Maps

end SNFCert.Roadmap.Thm52

#print axioms SNFCert.Roadmap.Thm52.Psi_maps_rel
#print axioms SNFCert.Roadmap.Thm52.Phi_maps_rel
#print axioms SNFCert.Roadmap.Thm52.theorem52_core
