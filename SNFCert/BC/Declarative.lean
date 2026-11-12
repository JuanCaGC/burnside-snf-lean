import SNFCert.BC.Clean

/-!
# Declarative description of the relations of `BC_n(G)` (task C9, T2)

`relationRows` produces the relations of `BC_n(G)` with loops, `flatMap`, `if`, normalisation and
de-duplication.  Here the same relations are written as **sets with quantifiers**, exactly as in
`docs/spec/bc_definition.md` §1 (paper §4: (C), (V), (B2)=(4.1)+(4.2)), as elements of the free abelian
group `FreeSym = Sym →₀ ℤ` on (formal) symbols:

* `GTab.declC`   : "for every symbol `s` and every `g ∈ G`:  `s − s^g`";
* `GTab.declV`   : "for every symbol with two positions `i < j`, `b_i + b_j = 0`:  `s`";
* `GTab.declB2eq`: "for positions `i < j` with `b_i = b_j`:  `s − (s with b_j deleted)`";
* `GTab.declB2a` : "for `b_i ≠ b_j`, some `b_k ∈ ⟨δ⟩`:  `s − s₁ − s₂`";
* `GTab.declB2b` : "for `b_i ≠ b_j`, no `b_k ∈ ⟨δ⟩`:  `s − s₁ − s₂ − (H̄,Y,β|_{H̄})`" (the `Θ₂` term).

The main theorem `lattice_decl` says that the lattice spanned by `relationRows` equals the image
of the span of `declRels` under `interp`, the map that sends the formal symbol `s` to its generator
(column).  `BCModel_equiv_decl` is the resulting description of `BCModel n E` as a quotient of
`ℤ^{#symbols}` by the declarative relations.
-/

namespace SNFCert.BC

open SNFCert Finsupp

/-- The free abelian group on (formal) symbols. -/
abbrev FreeSym := Sym →₀ ℤ

/-! ## Helper functions, defined once -/

/-- `eraseAt` is the standard `List.eraseIdx`. -/
theorem eraseAt_eq {α : Type} (l : List α) (i : ℕ) : eraseAt l i = l.eraseIdx i := by
  induction l generalizing i with
  | nil => simp [eraseAt]
  | cons x t ih => cases i <;> simp [eraseAt, ih]

/-- `setAt` is the standard `List.set`. -/
theorem setAt_eq {α : Type} (l : List α) (i : ℕ) (v : α) : setAt l i v = l.set i v := by
  induction l generalizing i with
  | nil => simp [setAt]
  | cons x t ih => cases i <;> simp [setAt, ih]

namespace Sym

/-- **REVIEW (helper `conj`):** `s^g = (gHg⁻¹, gYg⁻¹, β^g)`, where `β^g` = the multiset of the
characters `b^g(h') = b(g⁻¹ h' g)` (`conjChr`), re-sorted (a multiset is stored as a sorted list). -/
def conj (T : GTab) (g : ℕ) (s : Sym) : Sym :=
  { H := T.conjSub g s.H, Y := T.conjSub g s.Y, β := sortBy lexLt (s.β.map (T.conjChr g s.H)) }

/-- **REVIEW (helper `drop`):** `(H, Y, β ∖ {b_j})`: delete the entry at position `j` (paper (4.1)). -/
def dropAt (s : Sym) (j : ℕ) : Sym := { s with β := s.β.eraseIdx j }

/-- **REVIEW (helper `diff`):** `b_i − b_j` (pointwise difference of value lists mod `D`). -/
def diff (D : ℕ) (s : Sym) (i j : Fin s.β.length) : Chr := csub D (s.β.get i) (s.β.get j)

/-- **REVIEW (helper `replace`):** `(H, Y, β[i := c])`: replace the entry at position `i` by the
character `c` (the multiset is re-sorted). -/
def setAt (s : Sym) (i : ℕ) (c : Chr) : Sym := { s with β := sortBy lexLt (s.β.set i c) }

/-- **REVIEW (helper `restrict`):** `(K, Y, β|_K)` for `K ≤ H`: restrict every character to `K`
(values at the elements of `K`), keep `Y`. -/
def restrict (s : Sym) (K : List ℕ) : Sym :=
  { H := K, Y := s.Y, β := sortBy lexLt (s.β.map (GTab.restrictChr s.H K)) }

end Sym

/-- **REVIEW (helper `kernel`):** `ker δ = {x ∈ H | δ(x) = 0}` (as a sublist of `H`). -/
def kernelOf (H : List ℕ) (δ : Chr) : List ℕ := H.filter fun x => Chr.val H δ x = 0

/-! ## Interpretation of formal symbols as generators -/

/-- The generator (basis vector of `ℤ^{#symbols}`) named by the symbol `s`: `1` at the position where
`s` occurs in `syms`, `0` everywhere if `s` is not a symbol.  (If `syms` had repetitions it would be the
first occurrence; for a `GroupEnum`, `Roadmap.SymBridge.symbols_nodup` proves that `symbols` has none.) -/
def genVec (syms : List Sym) (s : Sym) : Fin syms.length → ℤ :=
  fun j => if syms.idxOf s = j.val then 1 else 0

/-- The linear map `FreeSym → ℤ^{#symbols}`, `single s a ↦ a • genVec s`. -/
noncomputable def interp (syms : List Sym) : FreeSym →ₗ[ℤ] (Fin syms.length → ℤ) :=
  Finsupp.linearCombination ℤ (genVec syms)

theorem interp_single (syms : List Sym) (s : Sym) (a : ℤ) :
    interp syms (single s a) = a • genVec syms s := by
  simp [interp]

/-! ## The relations, with quantifiers -/

namespace GTab

/-- **REVIEW (C):** spec §1 (C): for every symbol `s = (H,Y,β)` and **every** `g ∈ G`:
`(H,Y,β) − (gHg⁻¹, gYg⁻¹, β^g)`. -/
def declC (T : GTab) (n : ℕ) : Set FreeSym :=
  {r | ∃ s ∈ T.symbols n, ∃ g ∈ T.elems, r = single s 1 - single (s.conj T g) 1}

/-- **REVIEW (V):** spec §1 (V): `(H,Y,β)` itself (i.e. `(H,Y,β) = 0`) whenever `b_i + b_j = 0`
(the trivial character `czero H`) for two positions `i < j`. -/
def declV (T : GTab) (n : ℕ) : Set FreeSym :=
  {r | ∃ s ∈ T.symbols n, (∃ i j : Fin s.β.length, i < j ∧
      cadd T.exponent (s.β.get i) (s.β.get j) = czero s.H) ∧ r = single s 1}

/-- **REVIEW (B2, equal entries):** spec §1 (B2), `b_i = b_j`, positions `i < j`:
`(H,Y,β) − (H,Y,β ∖ {b_j})` (paper (4.1)). -/
def declB2eq (T : GTab) (n : ℕ) : Set FreeSym :=
  {r | ∃ s ∈ T.symbols n, ∃ i j : Fin s.β.length, i < j ∧ s.β.get i = s.β.get j ∧
      r = single s 1 - single (s.dropAt j) 1}

/-- **REVIEW (B2, `b_i ≠ b_j`, some `b_k ∈ ⟨δ⟩`):** with `δ = b_i − b_j`, `β₁ = β[i := b_i − b_j]`,
`β₂ = β[j := b_j − b_i]`: `(H,Y,β) − (H,Y,β₁) − (H,Y,β₂)`.  `⟨δ⟩` is `charSpan D H [δ]`, the
subgroup of `H^∨` generated by `δ`. -/
def declB2a (T : GTab) (n : ℕ) : Set FreeSym :=
  {r | ∃ s ∈ T.symbols n, ∃ i j : Fin s.β.length, i < j ∧ s.β.get i ≠ s.β.get j ∧
      (∃ b ∈ s.β, b ∈ charSpan T.exponent s.H [s.diff T.exponent i j]) ∧
      r = single s 1 - single (s.setAt i (s.diff T.exponent i j)) 1
            - single (s.setAt j (s.diff T.exponent j i)) 1}

/-- **REVIEW (B2, `b_i ≠ b_j`, no `b_k ∈ ⟨δ⟩`; the `Θ₂` term, paper (4.2)):**
`(H,Y,β) − (H,Y,β₁) − (H,Y,β₂) − (H̄, Y, β|_{H̄})` with `H̄ = ker δ`. -/
def declB2b (T : GTab) (n : ℕ) : Set FreeSym :=
  {r | ∃ s ∈ T.symbols n, ∃ i j : Fin s.β.length, i < j ∧ s.β.get i ≠ s.β.get j ∧
      ¬ (∃ b ∈ s.β, b ∈ charSpan T.exponent s.H [s.diff T.exponent i j]) ∧
      r = single s 1 - single (s.setAt i (s.diff T.exponent i j)) 1
            - single (s.setAt j (s.diff T.exponent j i)) 1
            - single (s.restrict (kernelOf s.H (s.diff T.exponent i j))) 1}

/-- **REVIEW:** all declarative relations of `BC_n(G)`. -/
def declRels (T : GTab) (n : ℕ) : Set FreeSym :=
  T.declC n ∪ T.declV n ∪ T.declB2eq n ∪ T.declB2a n ∪ T.declB2b n

end GTab

/-! ## Row vectors of the executable relations -/

theorem vec_cons (N : ℕ) (p : ℕ × ℤ) (r : SparseRow) (j : Fin N) :
    SparseRow.vec N (p :: r) j = (if p.1 = j.val then p.2 else 0) + SparseRow.vec N r j := by
  simp [SparseRow.vec, SparseRow.coeff_cons]

theorem vec_term (syms : List Sym) (s : Sym) (a : ℤ) (r : SparseRow) :
    SparseRow.vec syms.length ((GTab.colOf syms s, a) :: r) =
      interp syms (single s a) + SparseRow.vec syms.length r := by
  funext j
  simp [vec_cons, interp_single, genVec, GTab.colOf]

theorem mem_rawRows (T : GTab) (n : ℕ) (r : SparseRow) :
    r ∈ T.rawRows n ↔ ∃ s ∈ T.symbols n, r ∈ T.relC (T.symbols n) s ∨
      r ∈ GTab.relV T.exponent (T.symbols n) s ∨ r ∈ GTab.relB2 T.exponent (T.symbols n) s := by
  simp only [GTab.rawRows, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨s, hs, h⟩; exact ⟨s, hs, by tauto⟩
  · rintro ⟨s, hs, h⟩; exact ⟨s, hs, by tauto⟩

theorem getD_get (l : List Chr) (i : Fin l.length) : l.getD i [] = l.get i := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_lt (l : List Chr) (i : ℕ) (h : i < l.length) : l.getD i [] = l.get ⟨i, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]


theorem mem_relB2 (D : ℕ) (syms : List Sym) (s : Sym) (r : SparseRow) :
    r ∈ GTab.relB2 D syms s ↔
      (∃ i j : Fin s.β.length, i < j ∧ s.β.get i = s.β.get j ∧
          r = [(GTab.colOf syms s, 1), (GTab.colOf syms (s.dropAt j), -1)]) ∨
      (∃ i j : Fin s.β.length, i < j ∧ s.β.get i ≠ s.β.get j ∧
          (∃ b ∈ s.β, b ∈ charSpan D s.H [s.diff D i j]) ∧
          r = [(GTab.colOf syms s, 1), (GTab.colOf syms (s.setAt i (s.diff D i j)), -1),
               (GTab.colOf syms (s.setAt j (s.diff D j i)), -1)]) ∨
      (∃ i j : Fin s.β.length, i < j ∧ s.β.get i ≠ s.β.get j ∧
          ¬ (∃ b ∈ s.β, b ∈ charSpan D s.H [s.diff D i j]) ∧
          r = [(GTab.colOf syms s, 1), (GTab.colOf syms (s.setAt i (s.diff D i j)), -1),
               (GTab.colOf syms (s.setAt j (s.diff D j i)), -1),
               (GTab.colOf syms (s.restrict (kernelOf s.H (s.diff D i j))), -1)]) := by
  simp only [GTab.relB2, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, a1, ha1, h⟩
    by_cases hlt : a < a1
    · simp only [hlt, ↓reduceIte] at h
      have hc1 : s.β.getD a [] = s.β.get ⟨a, ha⟩ := getD_lt _ _ _
      have hc2 : s.β.getD a1 [] = s.β.get ⟨a1, ha1⟩ := getD_lt _ _ _
      by_cases heq : (s.β.getD a [] == s.β.getD a1 []) = true
      · simp only [heq, ↓reduceIte, List.mem_singleton] at h
        left
        refine ⟨⟨a, ha⟩, ⟨a1, ha1⟩, hlt, ?_, ?_⟩
        · rw [← hc1, ← hc2]; exact beq_iff_eq.mp heq
        · rw [h]; simp only [Sym.dropAt, eraseAt_eq]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        have hne : s.β.get ⟨a, ha⟩ ≠ s.β.get ⟨a1, ha1⟩ := by
          rw [← hc1, ← hc2]; intro e; exact heq (beq_iff_eq.mpr e)
        rw [hc1, hc2] at h
        by_cases hany : s.β.any (charSpan D s.H [csub D (s.β.getD a []) (s.β.getD a1 [])]).contains = true
        · rw [hc1, hc2] at hany
          simp only [hany, ↓reduceIte] at h
          simp only [List.mem_singleton] at h
          right; left
          refine ⟨⟨a, ha⟩, ⟨a1, ha1⟩, hlt, hne, ?_, ?_⟩
          · simp only [List.any_eq_true, List.contains_iff_mem] at hany
            exact hany
          · rw [h]; simp only [Sym.setAt, Sym.diff, setAt_eq]
        · rw [hc1, hc2] at hany
          simp only [hany, Bool.false_eq_true, ↓reduceIte] at h
          simp only [List.mem_singleton] at h
          right; right
          refine ⟨⟨a, ha⟩, ⟨a1, ha1⟩, hlt, hne, ?_, ?_⟩
          · simp only [List.any_eq_true, List.contains_iff_mem, not_exists, not_and] at hany ⊢
            exact hany
          · rw [h]; simp [Sym.setAt, Sym.diff, Sym.restrict, kernelOf, setAt_eq]; rfl
    · simp only [hlt, ↓reduceIte] at h
      simp at h
  · have key : ∀ (i j : Fin s.β.length), i < j →
        (s.β.getD i [] == s.β.getD j []) = decide (s.β.get i = s.β.get j) := by
      intro i j _; rw [getD_get, getD_get]; exact Bool.eq_iff_iff.mpr (by simp)
    have hdiff : ∀ (i j : Fin s.β.length), csub D (s.β.getD i []) (s.β.getD j []) = s.diff D i j := by
      intro i j; rw [getD_get, getD_get]; rfl
    rintro (⟨i, j, hij, heq, rfl⟩ | ⟨i, j, hij, hne, hany, rfl⟩ | ⟨i, j, hij, hne, hany, rfl⟩)
    · refine ⟨i, i.2, j, j.2, ?_⟩
      have hlt : (i : ℕ) < j := hij
      have hb : (s.β.getD i [] == s.β.getD j []) = true := by rw [key i j hij]; simpa using heq
      simp only [hlt, ↓reduceIte, hb, List.mem_singleton]
      simp [Sym.dropAt, eraseAt_eq]
    · refine ⟨i, i.2, j, j.2, ?_⟩
      have hlt : (i : ℕ) < j := hij
      have hb : ¬ (s.β.getD i [] == s.β.getD j []) = true := by rw [key i j hij]; simpa using hne
      have hb' : (s.β.any (charSpan D s.H [s.diff D i j]).contains) = true := by
        simpa [List.any_eq_true, List.contains_iff_mem] using hany
      simp only [hdiff]
      simp only [hlt, ↓reduceIte, hb, hb']
      simp [Sym.setAt, setAt_eq]
    · refine ⟨i, i.2, j, j.2, ?_⟩
      have hlt : (i : ℕ) < j := hij
      have hb : ¬ (s.β.getD i [] == s.β.getD j []) = true := by rw [key i j hij]; simpa using hne
      have hb' : ¬ (s.β.any (charSpan D s.H [s.diff D i j]).contains) = true := by
        simpa [List.any_eq_true, List.contains_iff_mem] using hany
      simp only [hdiff]
      simp only [hlt, ↓reduceIte, hb, hb']
      simp [Sym.setAt, Sym.restrict, kernelOf, setAt_eq]
      rfl


namespace GTab

theorem interp_mem_of_row (T : GTab) (n : ℕ) {r : SparseRow} (hr : r ∈ T.rawRows n)
    {x : FreeSym} (hx : r.vec (T.symbols n).length = interp (T.symbols n) x) :
    interp (T.symbols n) x ∈ rowLattice (T.symbols n).length (T.rawRows n) := by
  rw [← hx]; exact SparseRow.vec_mem_rowLattice hr

theorem vec_mem_of_decl (T : GTab) (n : ℕ) {r : SparseRow} {x : FreeSym}
    (hx : x ∈ T.declRels n) (hr : r.vec (T.symbols n).length = interp (T.symbols n) x) :
    r.vec (T.symbols n).length ∈
      (Submodule.span ℤ (T.declRels n)).map (interp (T.symbols n)) := by
  rw [hr]; exact Submodule.mem_map_of_mem (Submodule.subset_span hx)

/-- Every declarative relation is (the image of) a raw row. -/
theorem decl_le_raw (T : GTab) (n : ℕ) :
    (Submodule.span ℤ (T.declRels n)).map (interp (T.symbols n)) ≤
      rowLattice (T.symbols n).length (T.rawRows n) := by
  rw [Submodule.map_span, Submodule.span_le]
  rintro v ⟨x, hx, rfl⟩
  rcases hx with ((((hx | hx) | hx) | hx) | hx)
  · -- (C)
    obtain ⟨s, hs, g, hg, rfl⟩ := hx
    refine interp_mem_of_row T n (r := [(colOf (T.symbols n) s, 1),
      (colOf (T.symbols n) (s.conj T g), -1)]) ?_ ?_
    · rw [mem_rawRows]
      refine ⟨s, hs, Or.inl ?_⟩
      simp only [GTab.relC, List.mem_map]
      exact ⟨g, hg, rfl⟩
    · rw [vec_term, vec_term, SparseRow.vec_nil]
      simp [sub_eq_add_neg]
  · -- (V)
    obtain ⟨s, hs, ⟨i, j, hij, hc⟩, rfl⟩ := hx
    refine interp_mem_of_row T n (r := [(colOf (T.symbols n) s, 1)]) ?_ ?_
    · rw [mem_rawRows]
      refine ⟨s, hs, Or.inr (Or.inl ?_)⟩
      have : ((List.range s.β.length).any fun i => (List.range s.β.length).any fun j =>
          decide (i < j) && (cadd T.exponent (s.β.getD i []) (s.β.getD j []) == czero s.H)) = true := by
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨i, i.2, j, j.2, hij, by rw [getD_get, getD_get]; exact hc⟩
      unfold GTab.relV
      dsimp only
      split_ifs
      simp
    · rw [vec_term, SparseRow.vec_nil]; simp
  · -- (B2), b_i = b_j
    obtain ⟨s, hs, i, j, hij, heq, rfl⟩ := hx
    refine interp_mem_of_row T n (r := [(colOf (T.symbols n) s, 1),
      (colOf (T.symbols n) (s.dropAt j), -1)]) ?_ ?_
    · rw [mem_rawRows]
      exact ⟨s, hs, Or.inr (Or.inr ((mem_relB2 _ _ _ _).mpr (Or.inl ⟨i, j, hij, heq, rfl⟩)))⟩
    · rw [vec_term, vec_term, SparseRow.vec_nil]
      simp [sub_eq_add_neg]
  · -- (B2), b_i ≠ b_j, side condition holds
    obtain ⟨s, hs, i, j, hij, hne, hany, rfl⟩ := hx
    refine interp_mem_of_row T n (r := [(colOf (T.symbols n) s, 1),
      (colOf (T.symbols n) (s.setAt i (s.diff T.exponent i j)), -1),
      (colOf (T.symbols n) (s.setAt j (s.diff T.exponent j i)), -1)]) ?_ ?_
    · rw [mem_rawRows]
      exact ⟨s, hs, Or.inr (Or.inr ((mem_relB2 _ _ _ _).mpr
        (Or.inr (Or.inl ⟨i, j, hij, hne, hany, rfl⟩))))⟩
    · rw [vec_term, vec_term, vec_term, SparseRow.vec_nil]
      simp [sub_eq_add_neg, add_assoc]
  · -- (B2), b_i ≠ b_j, no b_k in ⟨δ⟩ (Θ₂)
    obtain ⟨s, hs, i, j, hij, hne, hany, rfl⟩ := hx
    refine interp_mem_of_row T n (r := [(colOf (T.symbols n) s, 1),
      (colOf (T.symbols n) (s.setAt i (s.diff T.exponent i j)), -1),
      (colOf (T.symbols n) (s.setAt j (s.diff T.exponent j i)), -1),
      (colOf (T.symbols n) (s.restrict (kernelOf s.H (s.diff T.exponent i j))), -1)]) ?_ ?_
    · rw [mem_rawRows]
      exact ⟨s, hs, Or.inr (Or.inr ((mem_relB2 _ _ _ _).mpr
        (Or.inr (Or.inr ⟨i, j, hij, hne, hany, rfl⟩))))⟩
    · rw [vec_term, vec_term, vec_term, vec_term, SparseRow.vec_nil]
      simp [sub_eq_add_neg, add_assoc]

/-- Every raw row is (the image of) a declarative relation. -/
theorem raw_le_decl (T : GTab) (n : ℕ) :
    rowLattice (T.symbols n).length (T.rawRows n) ≤
      (Submodule.span ℤ (T.declRels n)).map (interp (T.symbols n)) := by
  rw [rowLattice_le_iff]
  intro r hr
  obtain ⟨s, hs, h | h | h⟩ := (mem_rawRows T n r).mp hr
  · -- (C)
    simp only [GTab.relC, List.mem_map] at h
    obtain ⟨g, hg, rfl⟩ := h
    refine vec_mem_of_decl T n (x := single s 1 - single (s.conj T g) 1)
      (Or.inl (Or.inl (Or.inl (Or.inl ⟨s, hs, g, hg, rfl⟩)))) ?_
    rw [vec_term, vec_term, SparseRow.vec_nil]
    simp [sub_eq_add_neg, Sym.conj]
  · -- (V)
    unfold GTab.relV at h
    dsimp only at h
    split_ifs at h with hv
    · simp only [List.mem_singleton] at h
      subst h
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hv
      obtain ⟨i, hi, j, hj, hij, hc⟩ := hv
      refine vec_mem_of_decl T n (x := single s 1)
        (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, ?_⟩, rfl⟩)))) ?_
      · rw [← getD_lt _ _ hi, ← getD_lt _ _ hj]; exact hc
      · rw [vec_term, SparseRow.vec_nil]; simp
    · simp at h
  · -- (B2)
    rcases (mem_relB2 _ _ _ _).mp h with ⟨i, j, hij, heq, rfl⟩ | ⟨i, j, hij, hne, hany, rfl⟩ |
      ⟨i, j, hij, hne, hany, rfl⟩
    · refine vec_mem_of_decl T n (x := single s 1 - single (s.dropAt j) 1)
        (Or.inl (Or.inl (Or.inr ⟨s, hs, i, j, hij, heq, rfl⟩))) ?_
      rw [vec_term, vec_term, SparseRow.vec_nil]
      simp [sub_eq_add_neg]
    · refine vec_mem_of_decl T n (x := single s 1 - single (s.setAt i (s.diff T.exponent i j)) 1
          - single (s.setAt j (s.diff T.exponent j i)) 1)
        (Or.inl (Or.inr ⟨s, hs, i, j, hij, hne, hany, rfl⟩)) ?_
      rw [vec_term, vec_term, vec_term, SparseRow.vec_nil]
      simp [sub_eq_add_neg, add_assoc]
    · refine vec_mem_of_decl T n (x := single s 1 - single (s.setAt i (s.diff T.exponent i j)) 1
          - single (s.setAt j (s.diff T.exponent j i)) 1
          - single (s.restrict (kernelOf s.H (s.diff T.exponent i j))) 1)
        (Or.inr ⟨s, hs, i, j, hij, hne, hany, rfl⟩) ?_
      rw [vec_term, vec_term, vec_term, vec_term, SparseRow.vec_nil]
      simp [sub_eq_add_neg, add_assoc]

/-- **T2 (main theorem).** The lattice spanned by the rows of `relationRows` equals the image, in
`ℤ^{#symbols}`, of the span of the declarative relations.  In words: the loops and `flatMap`s of
`relationRows` produce exactly the quantified relations (C), (V), (B2) of the spec, no more and no
fewer. -/
theorem lattice_decl (T : GTab) (n : ℕ) :
    (Submodule.span ℤ (T.declRels n)).map (interp (T.symbols n)) =
      rowLattice (T.symbols n).length (T.relationRows n) := by
  rw [rowLattice_relationRows]
  exact le_antisymm (decl_le_raw T n) (raw_le_decl T n)

end GTab

/-- **T2 (corollary).** `BC_n(G)` (the group `BCModel n E` of the executable definition) is
`ℤ^{#symbols}` modulo the image of the span of the declarative relations:
the free abelian group on the symbols modulo (C), (V), (B2) as quantified in the spec. -/
noncomputable def BCModel.equivDecl (n : ℕ) {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) :
    BCModel n E ≃+ ((Fin (E.tab.symbols n).length → ℤ) ⧸
      (Submodule.span ℤ (E.tab.declRels n)).map (interp (E.tab.symbols n))) :=
  (Submodule.quotEquivOfEq _ _
    ((rowSpan_relMatrix _ _).trans (E.tab.lattice_decl n).symm)).toAddEquiv

end SNFCert.BC
