import Mathlib
import SNFCert.Roadmap.SymBridge2

/-!
# B6b-2, part 0 — tools shared by the (C) and `Θ₂` bridges

Two generic tools, both for an *arbitrary* enumerated finite group `E : GroupEnum G`:

* `transport` : "a model symbol built by `sortBy lexLt` from a list of model characters is again a model symbol
  and corresponds (`SymBridge.Rel`) to the abstract symbol `t'` as soon as its two subgroup lists and the images of its
  characters under `toCircle` are the data of `t'`".  This is how (C) and the `Θ₂` term are proved: the model builds a
  *new* symbol (`(gHg⁻¹, gYg⁻¹, β^g)` resp. `(H̄, Y, β|_H̄)`) by an explicit formula, the abstract side has a *given*
  symbol, and `transport` identifies the two **without** having to re-check the membership conditions of
  `GTab.symbols` by hand (they come from the abstract fields through `exists_model`).
* `isHom_of_tc` : a value list whose `toCircle` is multiplicative on `Hs` is an `isHom` list.

Also: the `insertBy` sort lemmas for `sortNat` (strictly increasing permutation of a duplicate free list), and the
table-level dictionary for `inv`/`conj` (`inv_idx`, `conj_idx`).  All PROVED (axioms at the end).
-/

namespace SNFCert.Roadmap.RelBridge

open SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SubgroupBridge SNFCert.Roadmap.SymBridge
open SNFCert.Roadmap.Thm52

/-! ## 1. `sortNat` is a sorting function -/

/-- `insertBy` for `<` on `ℕ` keeps a list non-decreasing. -/
theorem pairwise_insertBy_nat (x : ℕ) :
    ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (insertBy (fun a b => decide (a < b)) x l).Pairwise (· ≤ ·)
  | [] => by intro _; simp [insertBy]
  | y :: ys => by
    intro h
    rw [List.pairwise_cons] at h
    unfold insertBy
    by_cases hxy : x < y
    · simp only [hxy, decide_true, ite_true]
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, h.2⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy.le
        · exact hxy.le.trans (h.1 z hz)
      · exact h.1
    · simp only [hxy, decide_false, Bool.false_eq_true, ite_false]
      rw [List.pairwise_cons]
      refine ⟨?_, pairwise_insertBy_nat x ys h.2⟩
      intro z hz
      rcases (mem_insertBy _ _ _ _).mp hz with rfl | hz
      · exact not_lt.mp hxy
      · exact h.1 z hz

theorem sortNat_sorted : ∀ l : List ℕ, (sortNat l).Pairwise (· ≤ ·)
  | [] => by simp [sortNat, sortBy]
  | y :: t => by
    unfold sortNat sortBy at *
    simp only [List.foldr_cons]
    exact pairwise_insertBy_nat y _ (sortNat_sorted t)

theorem sortNat_perm (l : List ℕ) : (sortNat l).Perm l := sortBy_perm _ l

theorem mem_sortNat (l : List ℕ) (x : ℕ) : x ∈ sortNat l ↔ x ∈ l := mem_sortBy _ l x

/-- `sortNat` of a duplicate free list is *strictly* increasing (the form of `T.subgroups` entries). -/
theorem sortNat_pairwise_lt {l : List ℕ} (h : l.Nodup) : (sortNat l).Pairwise (· < ·) := by
  have hn : (sortNat l).Nodup := (sortNat_perm l).nodup_iff.mpr h
  exact ((sortNat_sorted l).and hn).imp fun {a b} ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

theorem sortNat_nodup {l : List ℕ} (h : l.Nodup) : (sortNat l).Nodup :=
  (sortNat_perm l).nodup_iff.mpr h

/-! ## 2. The table dictionary for `inv` and `conj` -/

section Table

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G}

/-- `T.inv` (first `j` with `i * j = 1`) is the index of the group inverse. -/
theorem inv_idx (E : GroupEnum G) (γ : G) : E.tab.inv (idx E γ) = idx E γ⁻¹ := by
  have hex : ∃ x ∈ E.tab.elems, (E.tab.mul (idx E γ) x == E.tab.one) = true := by
    refine ⟨idx E γ⁻¹, by simpa [GTab.elems, GroupEnum.tab] using idx_lt E γ⁻¹, ?_⟩
    rw [idx_mul, mul_inv_cancel, beq_iff_eq, idx_one]
  have hsome := List.find?_isSome.mpr hex
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
  have hp := List.find?_some ha
  have hmem := List.mem_of_find?_eq_some ha
  have hal : a < E.els.length := by simpa [GTab.elems, GroupEnum.tab] using hmem
  unfold GTab.inv
  rw [ha]
  simp only [Option.getD_some]
  have h1 : E.tab.mul (idx E γ) a = E.tab.one := by simpa using hp
  have h2 : idx E (γ * E.els[a]) = idx E 1 := by
    have := idx_mul E γ E.els[a]
    rw [idx_els E a hal] at this
    rw [← this, h1, idx_one]
  have h3 : γ * E.els[a] = 1 := idx_inj E h2
  have h4 : E.els[a] = γ⁻¹ := eq_inv_of_mul_eq_one_right h3
  rw [← h4, idx_els E a hal]

theorem conj_idx (E : GroupEnum G) (γ x : G) :
    E.tab.conj (idx E γ) (idx E x) = idx E (γ * x * γ⁻¹) := by
  unfold GTab.conj
  rw [inv_idx, idx_mul, idx_mul]

theorem conj_els (E : GroupEnum G) (γ : G) {x : ℕ} (hx : x < E.els.length) :
    E.tab.conj (idx E γ) x = idx E (γ * E.els[x] * γ⁻¹) := by
  have := conj_idx E γ E.els[x]
  rwa [idx_els E x hx] at this

end Table

section SymbolFacts

variable {G : Type} [Group G] [DecidableEq G]

/-- Every character occurring in a model symbol is a member of `T.chars D H`. -/
theorem symbol_chars {E : GroupEnum G} {n : ℕ} {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) :
    ∀ b ∈ s.β, b ∈ E.tab.chars E.tab.exponent s.H := by
  obtain ⟨-, -, -, -, r, -, hβ, -⟩ := (mem_symbols_iff _ _ _).mp hs
  exact fun b hb => (nz_props (mem_msets _ _ _ hβ b hb)).1

end SymbolFacts

/-! ## 3. `isHom` from `toCircle` -/

section IsHomOfTc

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {H : List ℕ} {Hs : Subgroup G}

/-- **A value list whose Circle-valued function is a character is a model homomorphism.**  If `χ` has the right
length, entries `< D`, and `toCircle E D H χ` is multiplicative on `Hs` (`IsChr Hs`), then `isHom D H χ = true`.
(The converse is `toCircle_isChr`.) -/
theorem isHom_of_tc (hL : IsListOf E H Hs) {D : ℕ} (hD : 0 < D) {χ : Chr}
    (hlen : χ.length = H.length) (hlt : ∀ x ∈ χ, x < D)
    (hchr : IsChr Hs (toCircle E D H χ)) : E.tab.isHom D H χ = true := by
  rw [isHom_iff]
  refine ⟨hlen, hlt, fun a ha b hb => ?_⟩
  have hal := hL.lt a ha
  have hbl := hL.lt b hb
  have haH : E.els[a] ∈ Hs := (hL.mem_iff _).mpr (by rw [idx_els E a hal]; exact ha)
  have hbH : E.els[b] ∈ Hs := (hL.mem_iff _).mpr (by rw [idx_els E b hbl]; exact hb)
  have hab : idx E (E.els[a] * E.els[b]) ∈ H := (hL.mem_iff _).mp (Hs.mul_mem haH hbH)
  have h := hchr.2 _ haH _ hbH
  simp only [toCircle, idx_els E a hal, idx_els E b hbl, ha, hb, hab, ↓reduceIte] at h
  rw [← idx_mul, idx_els E a hal, idx_els E b hbl] at hab
  rw [← idx_mul E E.els[a] E.els[b], idx_els E a hal, idx_els E b hbl] at h
  rw [← zeta_pow_add hD] at h
  have := (zeta_pow_eq_iff hD _ _).mp h
  rwa [Nat.mod_eq_of_lt (CharBridge.val_lt hD hlt H _), Nat.mod_mod] at this

end IsHomOfTc

/-! ## 4. The transport lemma -/

section Transport

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {n : ℕ}

/-- **Transport.**  Let `t'` be an abstract symbol, `H' Y'` strictly increasing index lists of its subgroups `t'.H`, `t'.Y`
(`IsListOf`), and `l` a list of model characters of `H'` (members of `T.chars D H'`) whose `toCircle` images form
the multiset `t'.β`.  Then the model symbol `(H', Y', sortBy lexLt l)` — the shape of every symbol the relations
(C), (B2) create — *is* a symbol of the model (`∈ E.tab.symbols n`) and corresponds to `t'`. -/
theorem transport {H' Y' : List ℕ} {l : List Chr} {t' : Thm52.Sym G n}
    (hH : IsListOf E H' t'.H) (hY : IsListOf E Y' t'.Y)
    (hHs : H'.Pairwise (· < ·)) (hYs : Y'.Pairwise (· < ·))
    (hl : ∀ χ ∈ l, χ ∈ E.tab.chars E.tab.exponent H')
    (hβ : ((l.map (tc E H') : List (G → Circle)) : Multiset (G → Circle)) = t'.β) :
    (⟨H', Y', sortBy lexLt l⟩ : SNFCert.BC.Sym) ∈ E.tab.symbols n ∧
      SymBridge.Rel E n ⟨H', Y', sortBy lexLt l⟩ t' := by
  obtain ⟨s, hs, hr⟩ := exists_model (E := E) t'
  obtain ⟨hHm, -, -, hYm, r, hr', hβm, -⟩ := (mem_symbols_iff _ _ _).mp hs
  have hHeq : s.H = H' := listOf_list_unique hr.1 hH (subgroups_sorted _ _ hHm) hHs
  have hYeq : s.Y = Y' :=
    listOf_list_unique hr.2.1 hY (subgroups_sorted _ _ ((mem_ysOf _ _ _).mp hYm).1) hYs
  have hs1 : ∀ χ ∈ s.β, χ ∈ E.tab.chars E.tab.exponent s.H :=
    fun χ hχ => (nz_props (mem_msets _ _ _ hβm χ hχ)).1
  have hsorted := ((mem_msets_iff _ _ (nz_sorted _ _ _) _).mp hβm).2.2
  have h2 : (↑(s.β.map (tc E s.H)) : Multiset (G → Circle)) = ↑(l.map (tc E H')) := by
    rw [← hr.2.2, hβ]
  rw [hHeq] at h2 hs1
  have hperm : (s.β.map (tc E H')).Perm (l.map (tc E H')) := Multiset.coe_eq_coe.mp h2
  have hperm2 := hperm.map (chrOf E H')
  rw [map_chrOf_tc hH _ hs1, map_chrOf_tc hH _ hl] at hperm2
  have hβeq : s.β = sortBy lexLt l :=
    List.Perm.eq_of_pairwise (fun a b _ _ hab hba => LeC.antisymm hab hba) hsorted (sortBy_sorted l)
      (hperm2.trans (sortBy_perm lexLt l).symm)
  obtain ⟨sH, sY, sβ⟩ := s
  simp only at hHeq hYeq hβeq
  subst hHeq hYeq hβeq
  exact ⟨hs, hr⟩

end Transport

end SNFCert.Roadmap.RelBridge

#print axioms SNFCert.Roadmap.RelBridge.transport
#print axioms SNFCert.Roadmap.RelBridge.isHom_of_tc
#print axioms SNFCert.Roadmap.RelBridge.sortNat_pairwise_lt
#print axioms SNFCert.Roadmap.RelBridge.inv_idx
