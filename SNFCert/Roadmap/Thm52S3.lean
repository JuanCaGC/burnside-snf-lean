import Mathlib
import SNFCert.Roadmap.Thm52Rel

/-!
# R7 — sanity checks of the abstract development on `S₃` (and a non-vacuity check)

* If every symbol's group `H` has no subgroup other than `1` and `H` (e.g. `H` of prime order — all nontrivial
  abelian subgroups of `S₃`), then `Ψ = Φ = id` and the relations of `BC` and `BC′` coincide
  (`relCore true = relCore false`): `Θ₂` never occurs because `H̄ = ker(b₁ - b₂) ⊊ H` is trivial.
  This is the content of R4 §4 ("`Ψ` is the identity on the 11 symbols of `S₃`, `BC₂′(S₃) = BC₂(S₃)` literally"),
  now **proved for the abstract `Sym`/`Ψ`/`Φ` for every `n`**, not only checked on the 11 symbols of the model.
* `S3_minimal`: for `G = S₃ = Perm (Fin 3)` the hypothesis holds.
* `c2Sym` (in `Thm52Example.lean`): an explicit symbol for `G = C₂` (so the structure `Sym` is not vacuous).
All PROVED.
-/

open Finset IncidenceAlgebra

namespace SNFCert.Roadmap.Thm52

open scoped Classical

variable {G : Type*} [Group G] {n : ℕ}

theorem IsChr.map_one' {H : Subgroup G} {b : G → Circle} (hb : IsChr H b) : b 1 = 1 := by
  have := hb.2 1 H.one_mem 1 H.one_mem
  simpa using this

/-- Restricting to the trivial subgroup always produces a zero (the nontrivial characters become trivial). -/
theorem rF_bot (s : Sym G n) : rF s ⊥ = 0 := by
  refine rF_eq_zero_of_not_zf fun hz => ?_
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 s.card_pos
  refine hz b hb ?_
  funext x
  by_cases hx : x ∈ (⊥ : Subgroup G)
  · rw [res_of_mem hx, Subgroup.mem_bot.1 hx]; exact (s.isChr b hb).map_one'
  · exact res_of_not_mem hx

section Minimal

variable [Fintype (Subgroup G)]

attribute [local instance] subgroupLFO

theorem Psi_single_of_minimal (s : Sym G n) (hp : ∀ K, K ≤ s.H → K = ⊥ ∨ K = s.H) :
    Psi (Finsupp.single s 1) = Finsupp.single s 1 := by
  rw [Psi_single, Finset.sum_eq_single s.H]
  · exact rF_self s
  · intro K hK hne
    rcases hp K (by simpa using hK) with rfl | h
    · exact rF_bot s
    · exact absurd h hne
  · intro h; simp at h

theorem Phi_single_of_minimal (s : Sym G n) (hp : ∀ K, K ≤ s.H → K = ⊥ ∨ K = s.H) :
    Phi (Finsupp.single s 1) = Finsupp.single s 1 := by
  rw [Phi_single, Finset.sum_eq_single s.H]
  · simp [rF_self]
  · intro K hK hne
    rcases hp K (by simpa using hK) with rfl | h
    · rw [rF_bot, smul_zero]
    · exact absurd h hne
  · intro h; simp at h

theorem Psi_eq_id_of_minimal (hp : ∀ (s : Sym G n) K, K ≤ s.H → K = ⊥ ∨ K = s.H) :
    (Psi : FreeSym G n →ₗ[ℤ] FreeSym G n) = LinearMap.id := by
  refine Finsupp.lhom_ext fun s a => ?_
  have h1 : (Finsupp.single s a : FreeSym G n) = a • Finsupp.single s 1 := by simp
  rw [h1, map_smul, Psi_single_of_minimal s (hp s)]; rfl

theorem Phi_eq_id_of_minimal (hp : ∀ (s : Sym G n) K, K ≤ s.H → K = ⊥ ∨ K = s.H) :
    (Phi : FreeSym G n →ₗ[ℤ] FreeSym G n) = LinearMap.id := by
  refine Finsupp.lhom_ext fun s a => ?_
  have h1 : (Finsupp.single s a : FreeSym G n) = a • Finsupp.single s 1 := by simp
  rw [h1, map_smul, Phi_single_of_minimal s (hp s)]; rfl

theorem theta_true_eq_zero_of_minimal {s s₁ s₂ : Sym G n} {b₁ b₂ : G → Circle}
    {rest : Multiset (G → Circle)} {Hb : Subgroup G} (h : B2Ctx s s₁ s₂ b₁ b₂ rest Hb)
    (hp : ∀ K, K ≤ s.H → K = ⊥ ∨ K = s.H) {δ : G → Circle} : theta true s δ Hb = 0 := by
  have hHb : Hb = ⊥ := by
    rcases hp Hb h.Hb_le with h1 | h1
    · exact h1
    · exact absurd h1.symm.le h.not_le
  unfold theta
  simp only [if_true]
  split_ifs
  · rfl
  · rw [hHb]; exact rF_bot s

/-- If every `H` is "minimal" (no subgroups but `1`, `H`), `BC` and `BC′` have literally the same relations. -/
theorem relCore_true_eq_false_of_minimal (hp : ∀ (s : Sym G n) K, K ≤ s.H → K = ⊥ ∨ K = s.H) :
    (relCore true : Submodule ℤ (FreeSym G n)) = relCore false := by
  have key : ∀ x : FreeSym G n, Rel true x ↔ Rel false x := by
    intro x
    constructor
    · intro hx
      cases hx with
      | V s b b' rest hs hb => exact Rel.V s b b' rest hs hb
      | eq s s' b rest hH hY hs hs' => exact Rel.eq s s' b rest hH hY hs hs'
      | b2 h =>
        have := Rel.b2 (θ := false) h
        rw [theta_false, sub_zero] at this
        rw [theta_true_eq_zero_of_minimal h (hp _), sub_zero]
        exact this
    · intro hx
      cases hx with
      | V s b b' rest hs hb => exact Rel.V s b b' rest hs hb
      | eq s s' b rest hH hY hs hs' => exact Rel.eq s s' b rest hH hY hs hs'
      | b2 h =>
        have := Rel.b2 (θ := true) h
        rw [theta_true_eq_zero_of_minimal h (hp _), sub_zero] at this
        rw [theta_false, sub_zero]
        exact this
  have hs : {x : FreeSym G n | Rel true x} = {x | Rel false x} := Set.ext key
  unfold relCore
  rw [hs]

end Minimal

/-! ## `S₃` -/

/-- In `S₃ = Perm (Fin 3)` every symbol's `H` has prime order (nontrivial abelian proper subgroup of a group of order 6),
hence no subgroups other than `1` and `H`. -/
theorem S3_minimal (s : Sym (Equiv.Perm (Fin 3)) n) (K : Subgroup (Equiv.Perm (Fin 3))) (hK : K ≤ s.H) :
    K = ⊥ ∨ K = s.H := by
  have hcomm : ∀ x ∈ s.H, ∀ y ∈ s.H, x * y = y * x := fun x hx y hy =>
    Subgroup.mem_centralizer_iff.1 (s.hY (s.hHY hy)) x hx
  have hbot : s.H ≠ ⊥ := by
    intro hH
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 s.card_pos
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (s.ne_one b hb)
    by_cases hxH : x ∈ s.H
    · rw [hH, Subgroup.mem_bot] at hxH
      exact hx (by rw [hxH]; exact (s.isChr b hb).map_one')
    · exact hx ((s.isChr b hb).1 x hxH)
  have htop : s.H ≠ ⊤ := by
    intro hH
    have := hcomm (Equiv.swap 0 1) (by rw [hH]; trivial) (Equiv.swap 1 2) (by rw [hH]; trivial)
    exact absurd this (by decide)
  have hG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hd : Nat.card s.H ∣ 6 := hG ▸ Subgroup.card_subgroup_dvd_card s.H
  have h1 : Nat.card s.H ≠ 1 := fun h => hbot (Subgroup.card_eq_one.1 h)
  have h6 : Nat.card s.H ≠ 6 := fun h => htop (Subgroup.eq_top_of_card_eq _ (h.trans hG.symm))
  have hprime : (Nat.card s.H).Prime := by
    have hle : Nat.card s.H ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    have hpos : 0 < Nat.card s.H := Nat.card_pos
    generalize Nat.card s.H = c at *
    interval_cases c <;>
      first | exact absurd rfl h1 | exact absurd rfl h6 | (exfalso; omega) | norm_num
  rcases (Nat.dvd_prime hprime).1 (Subgroup.card_dvd_of_le hK) with h | h
  · exact Or.inl (Subgroup.card_eq_one.1 h)
  · exact Or.inr (Subgroup.eq_of_le_of_card_ge hK h.ge)

theorem S3_Psi_eq_id [Fintype (Subgroup (Equiv.Perm (Fin 3)))] :
    (Psi : FreeSym (Equiv.Perm (Fin 3)) n →ₗ[ℤ] FreeSym (Equiv.Perm (Fin 3)) n) = LinearMap.id :=
  Psi_eq_id_of_minimal S3_minimal

theorem S3_Phi_eq_id [Fintype (Subgroup (Equiv.Perm (Fin 3)))] :
    (Phi : FreeSym (Equiv.Perm (Fin 3)) n →ₗ[ℤ] FreeSym (Equiv.Perm (Fin 3)) n) = LinearMap.id :=
  Phi_eq_id_of_minimal S3_minimal

/-- For `S₃` (every `n`) the relations of `BC` and `BC′` (without (C)) are literally equal. -/
theorem S3_relCore_eq [Fintype (Subgroup (Equiv.Perm (Fin 3)))] :
    (relCore true : Submodule ℤ (FreeSym (Equiv.Perm (Fin 3)) n)) = relCore false :=
  relCore_true_eq_false_of_minimal S3_minimal

end SNFCert.Roadmap.Thm52

#print axioms SNFCert.Roadmap.Thm52.S3_Psi_eq_id
#print axioms SNFCert.Roadmap.Thm52.S3_Phi_eq_id
#print axioms SNFCert.Roadmap.Thm52.S3_relCore_eq
