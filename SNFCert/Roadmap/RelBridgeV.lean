import Mathlib
import SNFCert.Roadmap.RelBridge

/-!
# B6b-1, part 2 — list lemmas (`setAt`, `eraseAt`, positions in a multiset list) and relation (V)

* **List lemmas** (`perm_eraseAt`, `setAt_perm`, `two_pos`, `exists_two_of_multiset`, `exists_pos_two`): the model manipulates the
  *sorted list* `s.β` by position (`getD i`, `setAt`, `eraseAt`); the paper manipulates the *multiset* `{b₁, b₂} ∪ rest`.  These
  lemmas translate between the two.
* **Relation (V)** (`relV_ne_nil_iff`, `V_model_to_abs`, `V_abs_to_model`): the model row `[(col s, 1)]` is produced exactly when
  two entries of `s.β` add to the trivial character (`cadd == czero`); this holds iff the abstract multiset has two members with
  product `1` (`toCircle_cadd`, `toCircle_czero`, `toCircle_injective`).

All PROVED; `#print axioms` at the end lists only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace SNFCert.Roadmap.RelBridge

open SNFCert SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SymBridge SNFCert.Roadmap.Thm52

/-! ## 1. Lists: `eraseAt`, `setAt`, positions -/

section Lists

variable {α : Type}

theorem perm_eraseAt : ∀ (l : List α) (i : ℕ) (hi : i < l.length), l.Perm (l[i] :: eraseAt l i)
  | [], i, hi => absurd hi (by simp)
  | x :: t, 0, _ => by simp [eraseAt]
  | x :: t, i + 1, hi => by
    have ih := perm_eraseAt t i (by simpa using hi)
    simp only [eraseAt, List.getElem_cons_succ]
    exact (List.Perm.cons x ih).trans (List.Perm.swap _ x _)

theorem setAt_perm : ∀ (l : List α) (i : ℕ) (_hi : i < l.length) (v : α),
    (setAt l i v).Perm (v :: eraseAt l i)
  | [], i, hi, v => absurd hi (by simp)
  | x :: t, 0, _, v => by simp [setAt, eraseAt]
  | x :: t, i + 1, hi, v => by
    have ih := setAt_perm t i (by simpa using hi) v
    simp only [setAt, eraseAt]
    exact (List.Perm.cons x ih).trans (List.Perm.swap _ x _)

theorem length_setAt : ∀ (l : List α) (i : ℕ) (v : α), (setAt l i v).length = l.length
  | [], _, _ => rfl
  | x :: t, 0, v => rfl
  | x :: t, i + 1, v => by simp [setAt, length_setAt t i v]

theorem length_eraseAt : ∀ (l : List α) (i : ℕ), i < l.length → (eraseAt l i).length + 1 = l.length
  | [], i, hi => absurd hi (by simp)
  | x :: t, 0, _ => by simp [eraseAt]
  | x :: t, i + 1, hi => by
    have := length_eraseAt t i (by simpa using hi)
    simp [eraseAt]; omega

theorem perm_move2 (x a b : α) (R : List α) : (x :: a :: b :: R).Perm (a :: b :: x :: R) :=
  (List.Perm.swap a x _).trans (List.Perm.cons a (List.Perm.swap b x R))

/-- Two positions `i < j` of a list: the list is `{l[i], l[j]} ∪ R`, erasing position `j` leaves `l[i] :: R`, and
replacing position `i` (resp. `j`) by `v` gives `v :: l[j] :: R` (resp. `l[i] :: v :: R`) -- as permutations. -/
theorem two_pos : ∀ (l : List α) (i j : ℕ) (hij : i < j) (hj : j < l.length),
    ∃ R : List α, l.Perm (l[i]'(by omega) :: l[j] :: R) ∧ (eraseAt l j).Perm (l[i]'(by omega) :: R) ∧
      (∀ v, (setAt l i v).Perm (v :: l[j] :: R)) ∧ (∀ w, (setAt l j w).Perm (l[i]'(by omega) :: w :: R))
  | [], i, j, _, hj => absurd hj (by simp)
  | x :: t, 0, 0, hij, _ => absurd hij (by omega)
  | x :: t, 0, j + 1, _, hj => by
    have hj' : j < t.length := by simpa using hj
    refine ⟨eraseAt t j, ?_, ?_, ?_, ?_⟩
    · simpa using List.Perm.cons x (perm_eraseAt t j hj')
    · simp [eraseAt]
    · intro v
      simpa [setAt] using List.Perm.cons v (perm_eraseAt t j hj')
    · intro w
      simp only [setAt, List.getElem_cons_zero, List.getElem_cons_succ]
      exact List.Perm.cons x (setAt_perm t j hj' w)
  | x :: t, i + 1, 0, hij, _ => absurd hij (by omega)
  | x :: t, i + 1, j + 1, hij, hj => by
    have hij' : i < j := by omega
    have hj' : j < t.length := by simpa using hj
    obtain ⟨R, h1, h2, h3, h4⟩ := two_pos t i j hij' hj'
    refine ⟨x :: R, ?_, ?_, ?_, ?_⟩
    · simp only [List.getElem_cons_succ]
      exact (List.Perm.cons x h1).trans (perm_move2 _ _ _ _)
    · simp only [eraseAt]
      exact (List.Perm.cons x h2).trans (List.Perm.swap _ x _)
    · intro v
      simp only [setAt, List.getElem_cons_succ]
      exact (List.Perm.cons x (h3 v)).trans (perm_move2 _ _ _ _)
    · intro w
      simp only [setAt, List.getElem_cons_succ]
      exact (List.Perm.cons x (h4 w)).trans (perm_move2 _ _ _ _)

/-- From `{f a, f a'} ∪ rest` (as a multiset image of a list) back to the list: it has two members `a, a'` mapping to the
two prescribed values, and the remaining list `R` maps to `rest`. -/
theorem exists_two_of_multiset {β : Type} [DecidableEq α] (l : List α) (f : α → β) (b b' : β)
    (rest : Multiset β) (h : ((l.map f : List β) : Multiset β) = b ::ₘ b' ::ₘ rest) :
    ∃ (a a' : α) (R : List α), l.Perm (a :: a' :: R) ∧ f a = b ∧ f a' = b' ∧
      ((R.map f : List β) : Multiset β) = rest := by
  have hb : b ∈ ((l.map f : List β) : Multiset β) := by rw [h]; exact Multiset.mem_cons_self _ _
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hb)
  have hp := List.perm_cons_erase ha
  have h1 : ((l.map f : List β) : Multiset β) = f a ::ₘ (((l.erase a).map f : List β) : Multiset β) := by
    rw [Multiset.cons_coe]; exact Multiset.coe_eq_coe.mpr (hp.map f)
  rw [h1] at h
  have h2 := Multiset.cons_inj_right _ |>.mp h
  have hb' : b' ∈ (((l.erase a).map f : List β) : Multiset β) := by rw [h2]; exact Multiset.mem_cons_self _ _
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hb')
  have hp' := List.perm_cons_erase ha'
  have h3 : (((l.erase a).map f : List β) : Multiset β) =
      f a' ::ₘ ((((l.erase a).erase a').map f : List β) : Multiset β) := by
    rw [Multiset.cons_coe]; exact Multiset.coe_eq_coe.mpr (hp'.map f)
  rw [h3] at h2
  exact ⟨a, a', (l.erase a).erase a', hp.trans (List.Perm.cons a hp'), rfl, rfl, (Multiset.cons_inj_right _).mp h2⟩

/-- Two members of a list (as a permutation `l ~ a :: c :: R`) sit at two different positions `i < j`. -/
theorem exists_pos_two {l R : List α} {a c : α} (h : l.Perm (a :: c :: R)) :
    ∃ (i j : ℕ) (hij : i < j) (hj : j < l.length),
      (l[i]'(by omega) = a ∧ l[j] = c) ∨ (l[i]'(by omega) = c ∧ l[j] = a) := by
  have ha : a ∈ l := h.symm.subset (by simp)
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  have hp : (l₁ ++ a :: l₂).Perm (a :: (l₁ ++ l₂)) := List.perm_middle
  have hc : c ∈ l₁ ++ l₂ := ((hp.symm.trans h).cons_inv).symm.subset (by simp)
  rcases List.mem_append.mp hc with h3 | h3
  · obtain ⟨q, hq, hqc⟩ := List.getElem_of_mem h3
    refine ⟨q, l₁.length, hq, by simp, Or.inr ⟨?_, ?_⟩⟩
    · rw [List.getElem_append_left hq]; exact hqc
    · simp
  · obtain ⟨q, hq, hqc⟩ := List.getElem_of_mem h3
    refine ⟨l₁.length, l₁.length + 1 + q, by omega, by simp; omega, Or.inl ⟨?_, ?_⟩⟩
    · simp
    · have e : l₁.length + 1 + q - l₁.length = q + 1 := by omega
      rw [List.getElem_append_right (by omega)]
      simp [e, hqc]

end Lists

/-! ## 2. Relation (V) -/

section V

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {n : ℕ}

/-- The entries of a model symbol's `β` are nonzero members of `T.chars D H`. -/
theorem symbol_chars_nz {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) :
    ∀ b ∈ s.β, b ∈ E.tab.chars E.tab.exponent s.H ∧ b ≠ czero s.H := by
  obtain ⟨-, -, -, -, r, -, hβ, -⟩ := (mem_symbols_iff _ _ _).mp hs
  exact fun b hb => nz_props (mem_msets _ _ _ hβ b hb)

theorem symbol_isHom {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) {b : Chr} (hb : b ∈ s.β) :
    E.tab.isHom E.tab.exponent s.H b = true ∧ b.length = s.H.length := by
  have h := isHom_of_mem_chars _ _ _ (symbol_chars_nz hs b hb).1
  exact ⟨h, ((isHom_iff _ _ _ _).mp h).1⟩

/-- `cadd` of two entries of `β` is the trivial character iff the product of the Circle-valued characters is `1`. -/
theorem cadd_eq_czero_iff {s : SNFCert.BC.Sym} {t : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n) (h : Rel E n s t)
    {b b' : Chr} (hb : b ∈ s.β) (hb' : b' ∈ s.β) :
    cadd E.tab.exponent b b' = czero s.H ↔ tc E s.H b * tc E s.H b' = 1 := by
  have hD := exponent_pos E.tab
  obtain ⟨h1, l1⟩ := symbol_isHom hs hb
  obtain ⟨h2, l2⟩ := symbol_isHom hs hb'
  have hadd := toCircle_cadd (E := E) (H := s.H) hD (l1.trans l2.symm)
  constructor
  · intro he
    have : tc E s.H (cadd E.tab.exponent b b') = 1 := by rw [he]; exact tc_czero E _
    rw [← hadd]; exact this
  · intro he
    refine toCircle_injective h.1 hD (isHom_cadd hD h1 h2) (isHom_czero E.tab hD _) ?_
    show tc E s.H (cadd E.tab.exponent b b') = tc E s.H (czero s.H)
    rw [tc_czero]
    exact (hadd.trans he)

/-- The `vanishes` flag of `relV`, unfolded. -/
theorem vanishes_iff (D : ℕ) (s : SNFCert.BC.Sym) :
    ((List.range s.β.length).any fun i => (List.range s.β.length).any fun j =>
        decide (i < j) && (cadd D (s.β.getD i []) (s.β.getD j []) == czero s.H)) = true ↔
      ∃ (i j : ℕ) (hij : i < j) (hj : j < s.β.length),
        cadd D (s.β[i]'(by omega)) (s.β[j]) = czero s.H := by
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, j, hj, hij, he⟩
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at he
    exact ⟨i, j, hij, hj, he⟩
  · rintro ⟨i, j, hij, hj, he⟩
    have hi : i < s.β.length := by omega
    refine ⟨i, hi, j, hj, hij, ?_⟩
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    exact he

/-- Two members of `β` add to the trivial character (the `vanishes` flag of `relV`, as a Prop). -/
def Vanish (D : ℕ) (s : SNFCert.BC.Sym) : Prop :=
  ∃ (i j : ℕ) (hij : i < j) (hj : j < s.β.length), cadd D (s.β[i]'(by omega)) (s.β[j]) = czero s.H

theorem relV_of_vanish {D : ℕ} {syms : List SNFCert.BC.Sym} {s : SNFCert.BC.Sym} (hv : Vanish D s) :
    GTab.relV D syms s = [[(GTab.colOf syms s, 1)]] := by
  dsimp only [GTab.relV]
  rw [if_pos ((vanishes_iff D s).mpr hv)]

theorem relV_of_not_vanish {D : ℕ} {syms : List SNFCert.BC.Sym} {s : SNFCert.BC.Sym} (hv : ¬ Vanish D s) :
    GTab.relV D syms s = [] := by
  dsimp only [GTab.relV]
  rw [if_neg (fun h => hv ((vanishes_iff D s).mp h))]

/-- **REVIEW (V), exact form.**  For the model symbol `s` corresponding to the abstract `t`: the model produces the row `(H,Y,β) = 0`
(`relV` is nonempty) **iff** the abstract multiset `t.β` has two members whose product is the trivial character. -/
theorem relV_ne_nil_iff {s : SNFCert.BC.Sym} {t : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n) (h : Rel E n s t) :
    GTab.relV E.tab.exponent (E.tab.symbols n) s ≠ [] ↔
      ∃ (b b' : G → Circle) (rest : Multiset (G → Circle)), t.β = b ::ₘ b' ::ₘ rest ∧ b * b' = 1 := by
  by_cases hv : Vanish E.tab.exponent s
  · rw [relV_of_vanish hv]
    simp only [ne_eq, List.cons_ne_self, not_false_eq_true, true_iff]
    obtain ⟨i, j, hij, hj, he⟩ := hv
    obtain ⟨R, hR, -, -, -⟩ := two_pos s.β i j hij hj
    have hi : i < s.β.length := by omega
    refine ⟨tc E s.H s.β[i], tc E s.H s.β[j], ((R.map (tc E s.H) : List (G → Circle)) : Multiset (G → Circle)), ?_, ?_⟩
    · rw [h.2.2]
      exact Multiset.coe_eq_coe.mpr (by simpa using hR.map (tc E s.H))
    · exact (cadd_eq_czero_iff hs h (List.getElem_mem hi) (List.getElem_mem hj)).mp he
  · rw [relV_of_not_vanish hv]
    simp only [ne_eq, not_true_eq_false, false_iff]
    rintro ⟨b, b', rest, hβ, hb⟩
    apply hv
    rw [h.2.2] at hβ
    obtain ⟨a, a', R, hperm, ha, ha', -⟩ := exists_two_of_multiset s.β (tc E s.H) b b' rest hβ
    obtain ⟨i, j, hij, hj, hij'⟩ := exists_pos_two hperm
    have haβ : a ∈ s.β := hperm.symm.subset (by simp)
    have ha'β : a' ∈ s.β := hperm.symm.subset (by simp)
    refine ⟨i, j, hij, hj, ?_⟩
    rcases hij' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact (cadd_eq_czero_iff hs h haβ ha'β).mpr (by rw [ha, ha']; exact hb)
    · rw [h1, h2]
      rw [(cadd_eq_czero_iff hs h ha'β haβ)]
      rw [ha, ha', mul_comm]; exact hb

/-- **REVIEW (V), model → abstract.**  Every row of `relV` is `colEquiv` of an abstract (V) generator `single t 1`. -/
theorem V_model_to_abs {s : SNFCert.BC.Sym} {t : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n) (h : Rel E n s t)
    {row : SparseRow} (hrow : row ∈ GTab.relV E.tab.exponent (E.tab.symbols n) s) :
    Thm52.Rel true (Finsupp.single t 1 : FreeSym G n) ∧
      colEquiv E n (Finsupp.single t 1) = rowVec (E.tab.symbols n).length row := by
  have hne : GTab.relV E.tab.exponent (E.tab.symbols n) s ≠ [] := List.ne_nil_of_mem hrow
  obtain ⟨b, b', rest, hβ, hb⟩ := (relV_ne_nil_iff hs h).mp hne
  have hv : Vanish E.tab.exponent s := by
    by_contra hv
    exact hne (relV_of_not_vanish hv)
  have hrow' : row = [(GTab.colOf (E.tab.symbols n) s, 1)] := by
    rw [relV_of_vanish hv] at hrow
    simpa using hrow
  refine ⟨Thm52.Rel.V t b b' rest hβ hb, ?_⟩
  rw [hrow']
  exact colEquiv_row1 hs h

/-- **REVIEW (V), abstract → model.**  Every abstract (V) generator `single t 1` (`t.β = b ::ₘ b' ::ₘ rest`, `b * b' = 1`) is
`colEquiv` of the row `[(col s, 1)]` that the model produces for the corresponding model symbol `s`. -/
theorem V_abs_to_model {t : Thm52.Sym G n} {b b' : G → Circle} {rest : Multiset (G → Circle)}
    (hs : t.β = b ::ₘ b' ::ₘ rest) (hb : b * b' = 1) :
    ∃ s : SNFCert.BC.Sym, s ∈ E.tab.symbols n ∧ Rel E n s t ∧
      [(GTab.colOf (E.tab.symbols n) s, 1)] ∈ GTab.relV E.tab.exponent (E.tab.symbols n) s ∧
      colEquiv E n (Finsupp.single t 1) =
        rowVec (E.tab.symbols n).length [(GTab.colOf (E.tab.symbols n) s, 1)] := by
  refine ⟨(modelSym E n t).1, (modelSym E n t).2, modelSym_rel E t, ?_, colEquiv_row1 (modelSym E n t).2 (modelSym_rel E t)⟩
  have hne := (relV_ne_nil_iff (modelSym E n t).2 (modelSym_rel E t)).mpr ⟨b, b', rest, hs, hb⟩
  have hv : Vanish E.tab.exponent (modelSym E n t).1 := by
    by_contra hv
    exact hne (relV_of_not_vanish hv)
  rw [relV_of_vanish hv]
  simp

end V

end SNFCert.Roadmap.RelBridge

#print axioms SNFCert.Roadmap.RelBridge.relV_ne_nil_iff
#print axioms SNFCert.Roadmap.RelBridge.V_model_to_abs
#print axioms SNFCert.Roadmap.RelBridge.V_abs_to_model
