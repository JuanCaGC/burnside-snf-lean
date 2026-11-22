import Mathlib
import SNFCert.Roadmap.Lemma51

/-!
# Lemma 5.1, milestone M5: the strong form of (5.2) and `BC_n(G) ≃ ⨁_{[H,Y]} B_n(H)/(C_{(H,Y)})`

`BCprime_strong`: `BC′_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})`, the product over the classes `[H,Y]` that contain at least one symbol, with `(H,Y)` the
chosen representative `Quot.out` of the class.  `BC_strong` composes it with `theorem52` (`BC_n(G) ≃ BC′_n(G)`).
This is paper (5.2)+(5.3)+Theorem 5.2 combined.  The product is finite (`Fintype (Subgroup G)`), hence a direct sum.
-/

namespace SNFCert.Roadmap.Thm52

open scoped Classical

variable {G : Type*} [Group G] {n : ℕ}

theorem IsChr.ne_one_exists {H : Subgroup G} {b : G → Circle} (hb : IsChr H b) (hne : b ≠ 1) : ∃ g ∈ H, b g ≠ 1 := by
  by_contra hcon
  apply hne
  funext g
  by_cases hg : g ∈ H
  · by_contra h1
    exact hcon ⟨g, hg, h1⟩
  · exact hb.1 g hg

/-- The `H` of a symbol is nontrivial. -/
theorem Sym.H_ne_bot (t : Sym G n) : t.H ≠ ⊥ := by
  intro hbot
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 t.card_pos
  obtain ⟨g, hg, hbg⟩ := (t.isChr b hb).ne_one_exists (t.ne_one b hb)
  rw [hbot, Subgroup.mem_bot] at hg
  subst hg
  exact hbg ((t.isChr b hb).map_one')

/-- The class representative `i.out` of a class that contains a symbol satisfies the hypotheses of `lemma51`. -/
theorem rep_facts {i : Quot (ClsRel (G := G))} (hi : ∃ s : Sym G n, symClass s = i) :
    i.out.1 ≤ i.out.2 ∧ i.out.2 ≤ Subgroup.centralizer (i.out.1 : Set G) ∧ i.out.1 ≠ ⊥ := by
  obtain ⟨s, hs⟩ := hi
  have h : symClass s = clsOf i.out.1 i.out.2 := by
    rw [hs]; unfold clsOf; rw [← Prod.mk.eta (p := i.out)]; exact (Quot.out_eq i).symm
  obtain ⟨g, hg⟩ := inCls_of_symClass i.out.1 i.out.2 h
  have e1 := (s.conj g).hHY
  have e2 := (s.conj g).hY
  have e3 := (s.conj g).H_ne_bot
  have hH : (s.conj g).H = i.out.1 := hg.1
  have hY : (s.conj g).Y = i.out.2 := hg.2
  rw [hH, hY] at e1 e2
  rw [hH] at e3
  exact ⟨e1, e2, e3⟩

theorem blk_subsingleton {i : Quot (ClsRel (G := G))} (hi : ¬ ∃ s : Sym G n, symClass s = i) :
    Subsingleton (Blk n i) := by
  have : IsEmpty {s : Sym G n // symClass s = i} := ⟨fun ⟨s, h⟩ => hi ⟨s, h⟩⟩
  exact Function.Surjective.subsingleton (Submodule.mkQ_surjective _)

/-- Cast between blocks of equal classes. -/
noncomputable def blkCongr {i j : Quot (ClsRel (G := G))} (h : i = j) : Blk n i ≃ₗ[ℤ] Blk n j := by
  subst h; exact LinearEquiv.refl _ _

variable [Fintype (Subgroup G)]

/-- Restriction of the product over all classes to the classes that contain a symbol: an isomorphism, since the other blocks are `0`. -/
noncomputable def restrictClasses :
    ((i : Quot (ClsRel (G := G))) → Blk n i) ≃ₗ[ℤ]
      ((c : {i : Quot (ClsRel (G := G)) // ∃ s : Sym G n, symClass s = i}) → Blk n c.1) :=
  LinearEquiv.ofBijective (LinearMap.pi fun c => LinearMap.proj c.1) (by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      funext i
      by_cases hi : ∃ s : Sym G n, symClass s = i
      · exact congrFun hx ⟨i, hi⟩
      · have := blk_subsingleton hi
        exact Subsingleton.elim _ _
    · intro y
      refine ⟨fun i => if h : ∃ s : Sym G n, symClass s = i then y ⟨i, h⟩ else 0, ?_⟩
      funext c
      simp [c.2])

/-- **REVIEW: strong form of (5.2) with Lemma 5.1.** `BC′_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})`, over the classes `[H,Y]` that contain a symbol, with
`(H,Y) = Quot.out` of the class (any representative gives an isomorphic factor, by `lemma51` applied to two representatives). -/
noncomputable def BCprime_strong :
    (FreeSym G n ⧸ (relBC false : Submodule ℤ (FreeSym G n))) ≃ₗ[ℤ]
      ((c : {i : Quot (ClsRel (G := G)) // ∃ s : Sym G n, symClass s = i}) →
        BnQuot c.1.out.1 c.1.out.2 n) :=
  BCprime_decomp.trans (restrictClasses.trans (LinearEquiv.piCongrRight fun c =>
    (blkCongr (n := n) (by
        unfold clsOf; rw [← Prod.mk.eta (p := c.1.out)] ; exact (Quot.out_eq c.1).symm : c.1 = clsOf c.1.out.1 c.1.out.2)).trans
      (lemma51 (rep_facts c.2).1 (rep_facts c.2).2.1 (rep_facts c.2).2.2)))

/-- **REVIEW: Theorem 5.2 + (5.2) + Lemma 5.1.** `BC_n(G) ≃ ∏_{[H,Y]} B_n(H)/(C_{(H,Y)})`: `theorem52` followed by `BCprime_strong`. -/
noncomputable def BC_strong :
    (FreeSym G n ⧸ (relBC true : Submodule ℤ (FreeSym G n))) ≃ₗ[ℤ]
      ((c : {i : Quot (ClsRel (G := G)) // ∃ s : Sym G n, symClass s = i}) →
        BnQuot c.1.out.1 c.1.out.2 n) :=
  theorem52.trans BCprime_strong

end SNFCert.Roadmap.Thm52

#print axioms SNFCert.Roadmap.Thm52.BC_strong
