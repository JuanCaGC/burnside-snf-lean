import Mathlib
import SNFCert.Roadmap.Thm52Rel

/-!
# R7 — Theorem 5.2, part 3: the conjugation relation (C), and the full `BC_n(G) ≃ BC′_n(G)`

(C): `(H, Y, β) = (gHg⁻¹, gYg⁻¹, β^g)` for all `g ∈ G`, with `b^g(x) = b(g⁻¹ x g)`.  The relation is the same in `BC` and `BC′`.
`Ψ`, `Φ` commute with conjugation (`rF_conj`, uses that `K ↦ gKg⁻¹` is an order automorphism of the subgroup
lattice, hence preserves `μ`), so they preserve the (C)-relations; combined with `Thm52Rel` this gives
`theorem52 : BC_n(G) ≃ BC′_n(G)` for every finite group `G`; for abelian `G` conjugation is trivial.
All PROVED (axioms at the end).
-/

open Finset IncidenceAlgebra

namespace SNFCert.Roadmap.Thm52

open scoped Classical

variable {G : Type*} [Group G] {n : ℕ}

/-! ## Conjugation of subgroups, characters, symbols -/

/-- `g K g⁻¹` (`x ∈ cSub g K ↔ g⁻¹ x g ∈ K`). -/
noncomputable def cSub (g : G) (K : Subgroup G) : Subgroup G := K.comap (MulAut.conj g⁻¹).toMonoidHom

theorem mem_cSub {g x : G} {K : Subgroup G} : x ∈ cSub g K ↔ g⁻¹ * x * g ∈ K := by
  simp [cSub, MulAut.conj_apply]

/-- Conjugation by `g` as an order automorphism of the subgroup lattice. -/
noncomputable def cSubIso (g : G) : Subgroup G ≃o Subgroup G where
  toFun K := cSub g K
  invFun K := cSub g⁻¹ K
  left_inv K := Subgroup.ext fun x => by simp [mem_cSub, mul_assoc]
  right_inv K := Subgroup.ext fun x => by simp [mem_cSub, mul_assoc]
  map_rel_iff' := by
    intro K L
    constructor
    · intro h x hx
      have h1 : g * x * g⁻¹ ∈ cSub g K := mem_cSub.2 (by simpa [mul_assoc] using hx)
      have := mem_cSub.1 (h h1)
      simpa [mul_assoc] using this
    · intro h x hx
      exact mem_cSub.2 (h (mem_cSub.1 hx))

theorem cSubIso_apply (g : G) (K : Subgroup G) : cSubIso g K = cSub g K := rfl

/-- The conjugate character `b^g (x) = b(g⁻¹ x g)`. -/
def cF (g : G) (b : G → Circle) : G → Circle := fun x => b (g⁻¹ * x * g)

theorem cF_apply (g : G) (b : G → Circle) (x : G) : cF g b x = b (g⁻¹ * x * g) := rfl

theorem cF_one (g : G) : cF g (1 : G → Circle) = 1 := rfl

theorem cF_inj (g : G) {b c : G → Circle} (h : cF g b = cF g c) : b = c := by
  funext z
  have := congrFun h (g * z * g⁻¹)
  have e : g⁻¹ * (g * z * g⁻¹) * g = z := by group
  rwa [cF_apply, cF_apply, e] at this

theorem cF_res (g : G) (K : Subgroup G) (b : G → Circle) :
    cF g (res K b) = res (cSub g K) (cF g b) := by
  funext x
  simp only [cF_apply, res_apply, mem_cSub]

/-- **REVIEW:** conjugation of a symbol, relation (C): `(H, Y, β)^g = (gHg⁻¹, gYg⁻¹, β^g)`. -/
noncomputable def Sym.conj (g : G) (s : Sym G n) : Sym G n where
  H := cSub g s.H
  Y := cSub g s.Y
  hHY := fun x hx => mem_cSub.2 (s.hHY (mem_cSub.1 hx))
  hY := by
    intro y hy
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have h1 := Subgroup.mem_centralizer_iff.1 (s.hY (mem_cSub.1 hy)) (g⁻¹ * h * g) (mem_cSub.1 hh)
    calc h * y = g * ((g⁻¹ * h * g) * (g⁻¹ * y * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * y * g) * (g⁻¹ * h * g)) * g⁻¹ := by rw [h1]
      _ = y * h := by group
  β := s.β.map (cF g)
  isChr := fun b hb => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
    refine ⟨fun x hx => (s.isChr c hc).1 _ (fun h => hx (mem_cSub.2 h)), fun x hx y hy => ?_⟩
    have e : g⁻¹ * (x * y) * g = (g⁻¹ * x * g) * (g⁻¹ * y * g) := by group
    simp only [cF_apply]
    rw [e]
    exact (s.isChr c hc).2 _ (mem_cSub.1 hx) _ (mem_cSub.1 hy)
  ne_one := fun b hb => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
    intro e
    exact s.ne_one c hc (cF_inj g (by rw [e]; rfl))
  card_pos := by simpa using s.card_pos
  card_le := by simpa using s.card_le
  gen := fun x hx h => by
    have h1 : g⁻¹ * x * g = 1 := s.gen _ (mem_cSub.1 hx) fun c hc => by
      have := h (cF g c) (Multiset.mem_map_of_mem _ hc)
      simpa [cF_apply] using this
    calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
      _ = 1 := by rw [h1]; group

theorem ZF_conj (g : G) (s : Sym G n) (K : Subgroup G) : ZF (s.conj g) (cSub g K) ↔ ZF s K := by
  constructor
  · intro h c hc e
    refine h (cF g c) (Multiset.mem_map_of_mem _ hc) ?_
    rw [← cF_res, e]; rfl
  · intro h b hb
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
    rw [← cF_res]
    intro e
    exact h c hc (cF_inj g (by rw [e]; rfl))

theorem conj_restr (g : G) (s : Sym G n) {K : Subgroup G} (hK : K ≤ s.H) (hz : ZF s K)
    (hK' : cSub g K ≤ (s.conj g).H) (hz' : ZF (s.conj g) (cSub g K)) :
    (s.restr K hK hz).conj g = (s.conj g).restr (cSub g K) hK' hz' := by
  ext1
  · rfl
  · rfl
  · show (s.β.map (res K)).map (cF g) = (s.β.map (cF g)).map (res (cSub g K))
    rw [Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun b _ => cF_res g K b

/-- For abelian `G`, conjugation is trivial. -/
theorem conj_eq_self_of_comm (hG : ∀ a b : G, a * b = b * a) (g : G) (s : Sym G n) : s.conj g = s := by
  have hc : ∀ x : G, g⁻¹ * x * g = x := fun x => by rw [hG g⁻¹ x, inv_mul_cancel_right]
  ext1
  · exact Subgroup.ext fun x => by change x ∈ cSub g s.H ↔ _; rw [mem_cSub, hc]
  · exact Subgroup.ext fun x => by change x ∈ cSub g s.Y ↔ _; rw [mem_cSub, hc]
  · show s.β.map (cF g) = s.β
    rw [Multiset.map_congr rfl (fun b _ => (funext fun x => by simp [cF_apply, hc] : cF g b = b)),
      Multiset.map_id']

/-! ## The relation (C) and the full relation lattices -/

/-- **REVIEW:** relation (C): `s - s^g` for every symbol `s` and `g ∈ G`. -/
noncomputable def relC : Submodule ℤ (FreeSym G n) :=
  Submodule.span ℤ {x | ∃ (g : G) (s : Sym G n), x = Finsupp.single s 1 - Finsupp.single (s.conj g) 1}

/-- **REVIEW:** `BC_n(G) = FreeSym ⧸ relBC true` and `BC′_n(G) = FreeSym ⧸ relBC false`:
relations (C), (V), (4.1), (4.2) resp. (B2′). -/
noncomputable def relBC (θ : Bool) : Submodule ℤ (FreeSym G n) := relCore θ ⊔ relC

theorem relC_mem (g : G) (s : Sym G n) : Finsupp.single s 1 - Finsupp.single (s.conj g) 1 ∈ (relC : Submodule ℤ (FreeSym G n)) :=
  Submodule.subset_span ⟨g, s, rfl⟩

theorem rF_conj (g : G) (s : Sym G n) (K : Subgroup G) :
    rF s K - rF (s.conj g) (cSub g K) ∈ (relC : Submodule ℤ (FreeSym G n)) := by
  by_cases h : K ≤ s.H ∧ ZF s K
  · have h1 : cSub g K ≤ (s.conj g).H := (cSubIso g).monotone h.1
    have h2 : ZF (s.conj g) (cSub g K) := (ZF_conj g s K).2 h.2
    rw [rF_eq_single h.1 h.2, rF_eq_single h1 h2, ← conj_restr g s h.1 h.2 h1 h2]
    exact relC_mem g _
  · have h' : ¬ (cSub g K ≤ (s.conj g).H ∧ ZF (s.conj g) (cSub g K)) := fun h' =>
      h ⟨(cSubIso g).le_iff_le.1 h'.1, (ZF_conj g s K).1 h'.2⟩
    rw [rF, dif_neg h, rF, dif_neg h', sub_zero]
    exact zero_mem _

section Maps

variable [Fintype (Subgroup G)]

attribute [local instance] subgroupLFO

/-- The Möbius function of the subgroup lattice is invariant under conjugation. -/
theorem mu_cSub (g : G) (K H : Subgroup G) : mu ℤ (cSub g K) (cSub g H) = mu ℤ K H := by
  have := mu_map (cSubIso g).toOrderEmbedding (fun a b => by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, OrderIso.coe_toOrderEmbedding,
      RelEmbedding.coe_toEmbedding]
    constructor
    · intro hx
      refine ⟨(cSubIso g).symm x, ⟨?_, ?_⟩, by simp⟩
      · rw [← (cSubIso g).le_iff_le]; simpa using hx.1
      · rw [← (cSubIso g).le_iff_le]; simpa using hx.2
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨(cSubIso g).monotone h1, (cSubIso g).monotone h2⟩) K H
  exact this

theorem Psi_conj (g : G) (s : Sym G n) :
    Psi (Finsupp.single s 1 - Finsupp.single (s.conj g) 1) ∈ (relC : Submodule ℤ (FreeSym G n)) := by
  rw [map_sub, Psi_single, Psi_single]
  have : ∑ K ∈ univ.filter (· ≤ (s.conj g).H), rF (s.conj g) K =
      ∑ K ∈ univ.filter (· ≤ s.H), rF (s.conj g) (cSub g K) := by
    symm
    refine Finset.sum_equiv (cSubIso g).toEquiv (fun K => ?_) (fun K _ => rfl)
    simp only [mem_filter, mem_univ, true_and]
    exact ((cSubIso g).le_iff_le).symm
  rw [this, ← Finset.sum_sub_distrib]
  exact sum_mem fun K _ => rF_conj g s K

theorem Phi_conj (g : G) (s : Sym G n) :
    Phi (Finsupp.single s 1 - Finsupp.single (s.conj g) 1) ∈ (relC : Submodule ℤ (FreeSym G n)) := by
  rw [map_sub, Phi_single, Phi_single]
  have : ∑ K ∈ univ.filter (· ≤ (s.conj g).H), mu ℤ K (s.conj g).H • rF (s.conj g) K =
      ∑ K ∈ univ.filter (· ≤ s.H), mu ℤ K s.H • rF (s.conj g) (cSub g K) := by
    symm
    refine Finset.sum_equiv (cSubIso g).toEquiv (fun K => ?_) (fun K _ => ?_)
    · simp only [mem_filter, mem_univ, true_and]
      exact ((cSubIso g).le_iff_le).symm
    · show _ = mu ℤ (cSub g K) (cSub g s.H) • _
      rw [mu_cSub]
      rfl
  rw [this, ← Finset.sum_sub_distrib]
  refine sum_mem fun K _ => ?_
  rw [← smul_sub]
  exact Submodule.smul_of_tower_mem _ _ (rF_conj g s K)

theorem Psi_maps_relBC : (relBC true : Submodule ℤ (FreeSym G n)).map Psi ≤ relBC false := by
  rw [relBC, Submodule.map_sup, sup_le_iff]
  refine ⟨Psi_maps_rel.trans le_sup_left, ?_⟩
  rw [relC, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨x, ⟨g, s, rfl⟩, rfl⟩
  exact Submodule.mem_sup_right (Psi_conj g s)

theorem Phi_maps_relBC : (relBC false : Submodule ℤ (FreeSym G n)).map Phi ≤ relBC true := by
  rw [relBC, Submodule.map_sup, sup_le_iff]
  refine ⟨Phi_maps_rel.trans le_sup_left, ?_⟩
  rw [relC, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨x, ⟨g, s, rfl⟩, rfl⟩
  exact Submodule.mem_sup_right (Phi_conj g s)

theorem map_Psi_relBC : (relBC true : Submodule ℤ (FreeSym G n)).map Psi = relBC false := by
  refine le_antisymm Psi_maps_relBC fun y hy => ?_
  refine ⟨Phi y, Phi_maps_relBC ⟨y, hy, rfl⟩, ?_⟩
  simpa using LinearMap.congr_fun (Psi_Phi (G := G) (n := n)) y

/-- **Theorem 5.2 (first half; L9), full statement.**  For every finite group `G` and `n`, `Ψ` induces an isomorphism
`BC_n(G) = SC_n(G)/(C,V,B2) ≃ BC′_n(G) = SC_n(G)/(C,V,B2′)`, with inverse induced by `Φ`. -/
noncomputable def theorem52 :
    (FreeSym G n ⧸ (relBC true : Submodule ℤ (FreeSym G n))) ≃ₗ[ℤ]
      (FreeSym G n ⧸ (relBC false : Submodule ℤ (FreeSym G n))) :=
  Submodule.Quotient.equiv _ _ PsiEquiv map_Psi_relBC

/-- **REVIEW:** `theorem52` is the map induced by `Ψ`: it sends the class of `x` in `BC_n(G)` to the class of `Ψ x` in
`BC′_n(G)`.  (Without this lemma the statement of `theorem52` only says that *some* isomorphism exists.)
Line by line: left side, `theorem52` applied to the class `[x]` modulo `relBC true` (relations (C), (V), (B2));
right side, the class of `Psi x` modulo `relBC false` (relations (C), (V), (B2′)); `Psi` is the `Ψ` of §5.4. -/
@[simp] theorem theorem52_mk (x : FreeSym G n) :
    theorem52 (Submodule.Quotient.mk x : FreeSym G n ⧸ (relBC true : Submodule ℤ (FreeSym G n))) =
      Submodule.Quotient.mk (Psi x) := rfl

/-- **REVIEW:** the inverse of `theorem52` is the map induced by `Φ` (the Möbius-inverse of `Ψ`, §5.4): it sends the
class of `y` in `BC′_n(G)` to the class of `Φ y` in `BC_n(G)`. -/
@[simp] theorem theorem52_symm_mk (y : FreeSym G n) :
    theorem52.symm (Submodule.Quotient.mk y : FreeSym G n ⧸ (relBC false : Submodule ℤ (FreeSym G n))) =
      Submodule.Quotient.mk (Phi y) := rfl

/-- For abelian `G` the (C)-relations are trivial, so `relBC θ = relCore θ`. -/
theorem relC_eq_bot_of_comm (hG : ∀ a b : G, a * b = b * a) :
    (relC : Submodule ℤ (FreeSym G n)) = ⊥ := by
  rw [relC, Submodule.span_eq_bot]
  rintro _ ⟨g, s, rfl⟩
  simp [conj_eq_self_of_comm hG]

theorem relBC_eq_relCore_of_comm (hG : ∀ a b : G, a * b = b * a) (θ : Bool) :
    (relBC θ : Submodule ℤ (FreeSym G n)) = relCore θ := by
  rw [relBC, relC_eq_bot_of_comm hG, sup_bot_eq]

end Maps

end SNFCert.Roadmap.Thm52

#print axioms SNFCert.Roadmap.Thm52.Psi_maps_relBC
#print axioms SNFCert.Roadmap.Thm52.Phi_maps_relBC
#print axioms SNFCert.Roadmap.Thm52.theorem52
#print axioms SNFCert.Roadmap.Thm52.relBC_eq_relCore_of_comm
