import Mathlib
import SNFCert.Roadmap.SymBridge2
import SNFCert.Roadmap.Thm52Conj

/-!
# B6b-1, part 1 — column indexing: `FreeSym G n ≃ₗ[ℤ] (Fin #symbols → ℤ)`, and sparse rows as vectors

The model `BCModel n E` is `ℤ^{#symbols}` modulo the *rows* of `relationRows` (sparse rows `(column, coefficient)`),
where the column of a symbol is its position `idxOf` in the list `E.tab.symbols n` (`GTab.colOf`).
R7's group is `FreeSym G n = (Sym G n →₀ ℤ)` modulo `relBC`.  This file builds the identification of the two free modules
and proves how basis vectors / sparse rows correspond.

* `symIdx E n : {s // s ∈ syms} ≃ Fin syms.length` — position in the (duplicate-free, `symbols_nodup`) list.
* `colEquiv E n : FreeSym G n ≃ₗ[ℤ] (Fin syms.length → ℤ)` — composition of `symbolsEquiv.symm` (B6a), `symIdx`
  and `Finsupp.linearEquivFunOnFinite`.
* `colEquiv_single` : if the model symbol `s` corresponds (`Rel`) to the abstract `t`, then
  `colEquiv (single t a) = Pi.single (colOf syms s) a` (and `colOf syms s < #syms`).
* `rowVec N r` : a sparse row as a vector `Fin N → ℤ` (`j ↦ r.coeff j`); lemmas for one, two and three term rows.

Everything is PROVED (see `#print axioms` at the end).
-/

namespace SNFCert.Roadmap.RelBridge

open SNFCert SNFCert.BC SNFCert.Roadmap.CharBridge SNFCert.Roadmap.SymBridge SNFCert.Roadmap.Thm52

/-- The derived `BEq` on model symbols is lawful (needed because `colOf` is `List.idxOf`, which uses `==`). -/
theorem beq_sym_eq (a b : SNFCert.BC.Sym) : (a == b) = (a.H == b.H && (a.Y == b.Y && a.β == b.β)) := by
  cases a; cases b
  simp [BEq.beq, SNFCert.BC.instBEqSym.beq]

instance : LawfulBEq SNFCert.BC.Sym where
  eq_of_beq {a b} h := by
    rw [beq_sym_eq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases a; cases b; simp_all
  rfl {a} := by
    rw [beq_sym_eq]; simp

section Cols

variable {G : Type} [Group G] [DecidableEq G]

/-- **REVIEW:** column index of a model symbol: its position in `E.tab.symbols n`. -/
def colFin (E : GroupEnum G) (n : ℕ) (s : {s // s ∈ E.tab.symbols n}) : Fin (E.tab.symbols n).length :=
  ⟨(E.tab.symbols n).idxOf s.1, List.idxOf_lt_length_iff.mpr s.2⟩

/-- The symbol sitting in column `i`. -/
def symAt (E : GroupEnum G) (n : ℕ) (i : Fin (E.tab.symbols n).length) : {s // s ∈ E.tab.symbols n} :=
  ⟨(E.tab.symbols n)[i], List.getElem_mem _⟩

/-- Positions in the duplicate-free list `symbols` are the same thing as members of the list. -/
def symIdx (E : GroupEnum G) (n : ℕ) : {s // s ∈ E.tab.symbols n} ≃ Fin (E.tab.symbols n).length where
  toFun := colFin E n
  invFun := symAt E n
  left_inv _ := Subtype.ext (List.getElem_idxOf _)
  right_inv i := Fin.ext ((symbols_nodup E n).idxOf_getElem i i.2)

theorem colFin_val (E : GroupEnum G) (n : ℕ) (s : {s // s ∈ E.tab.symbols n}) :
    ((colFin E n s : Fin _) : ℕ) = GTab.colOf (E.tab.symbols n) s.1 := rfl

theorem colOf_lt (E : GroupEnum G) {n : ℕ} {s : SNFCert.BC.Sym} (hs : s ∈ E.tab.symbols n) :
    GTab.colOf (E.tab.symbols n) s < (E.tab.symbols n).length := List.idxOf_lt_length_iff.mpr hs

/-- **REVIEW — the column identification.**  `FreeSym G n = (Sym G n →₀ ℤ)` is identified with `ℤ^{#symbols}`:
first transport along `symbolsEquiv.symm` (B6a: abstract symbols ↔ model symbols), then along the position
`symIdx` of the model symbol in `E.tab.symbols n`, then forget finite support. -/
noncomputable def colEquiv (E : GroupEnum G) (n : ℕ) : FreeSym G n ≃ₗ[ℤ] (Fin (E.tab.symbols n).length → ℤ) :=
  (Finsupp.domLCongr (symbolsEquiv E n).symm).trans
    ((Finsupp.domLCongr (symIdx E n)).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin (E.tab.symbols n).length)))

/-- The model symbol (with proof of membership) corresponding to the abstract symbol `t`. -/
noncomputable def modelSym (E : GroupEnum G) (n : ℕ) (t : Thm52.Sym G n) : {s // s ∈ E.tab.symbols n} :=
  (symbolsEquiv E n).symm t

theorem modelSym_rel (E : GroupEnum G) {n : ℕ} (t : Thm52.Sym G n) : Rel E n (modelSym E n t).1 t := by
  have h : symbolsEquiv E n (modelSym E n t) = t := (symbolsEquiv E n).apply_symm_apply t
  have h' : symOfModel (modelSym E n t).2 = t := h
  have := symOfModel_rel (E := E) (modelSym E n t).2
  rwa [h'] at this

/-- The abstract partner of a model symbol is `symbolsEquiv` of it. -/
theorem modelSym_eq {E : GroupEnum G} {n : ℕ} {s : SNFCert.BC.Sym} {t : Thm52.Sym G n}
    (hs : s ∈ E.tab.symbols n) (h : Rel E n s t) : modelSym E n t = ⟨s, hs⟩ := by
  have h1 : symbolsEquiv E n ⟨s, hs⟩ = t := rel_fun (symOfModel_rel hs) h
  exact (Equiv.symm_apply_eq _).mpr h1.symm

/-- **Basis vectors.**  If the model symbol `s` (column `colOf syms s`) corresponds to the abstract symbol `t`, then the
generator `single t a` of `FreeSym` is the vector `a · e_{colOf syms s}`. -/
theorem colEquiv_single {E : GroupEnum G} {n : ℕ} {s : SNFCert.BC.Sym} {t : Thm52.Sym G n}
    (hs : s ∈ E.tab.symbols n) (h : Rel E n s t) (a : ℤ) :
    colEquiv E n (Finsupp.single t a) =
      Pi.single (⟨GTab.colOf (E.tab.symbols n) s, colOf_lt E hs⟩ : Fin (E.tab.symbols n).length) a := by
  have hm := modelSym_eq hs h
  have h1 : (symbolsEquiv E n).symm t = ⟨s, hs⟩ := hm
  simp only [colEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_single, h1]
  have h2 : symIdx E n ⟨s, hs⟩ = ⟨GTab.colOf (E.tab.symbols n) s, colOf_lt E hs⟩ := rfl
  rw [h2]
  simp

/-- Conversely every column is hit: the abstract symbol sitting in column `i`. -/
theorem colEquiv_single_symAt (E : GroupEnum G) (n : ℕ) (i : Fin (E.tab.symbols n).length) (a : ℤ) :
    colEquiv E n (Finsupp.single (symbolsEquiv E n (symAt E n i)) a) = Pi.single i a := by
  have hs := (symAt E n i).2
  have := colEquiv_single (E := E) hs (symOfModel_rel hs) a
  change colEquiv E n (Finsupp.single (symOfModel hs) a) = _
  rw [this]
  have h2 : (⟨GTab.colOf (E.tab.symbols n) (symAt E n i).1, colOf_lt E hs⟩ : Fin (E.tab.symbols n).length) = i :=
    (symIdx E n).right_inv i
  rw [h2]

end Cols

/-! ## Sparse rows as vectors -/

section Rows

/-- A sparse row as a vector of `ℤ^N` (the `i`-th row of `relMatrix` is `rowVec` of `rows[i]`). -/
def rowVec (N : ℕ) (r : SparseRow) : Fin N → ℤ := fun j => r.coeff j

theorem coeff_cons (c : ℕ) (a : ℤ) (r : SparseRow) (j : ℕ) :
    SparseRow.coeff ((c, a) :: r) j = (if c = j then a else 0) + SparseRow.coeff r j := by
  simp [SparseRow.coeff]

theorem rowVec_nil (N : ℕ) : rowVec N [] = 0 := by
  funext j; simp [rowVec, SparseRow.coeff]

theorem rowVec_cons {N : ℕ} {c : ℕ} (hc : c < N) (a : ℤ) (r : SparseRow) :
    rowVec N ((c, a) :: r) = Pi.single (⟨c, hc⟩ : Fin N) a + rowVec N r := by
  funext j
  simp only [rowVec, coeff_cons, Pi.add_apply]
  by_cases h : j = ⟨c, hc⟩
  · subst h; simp
  · have : c ≠ (j : ℕ) := fun e => h (Fin.ext e.symm)
    simp [h, this]

theorem rowVec_one {N c : ℕ} (hc : c < N) :
    rowVec N [(c, 1)] = Pi.single (⟨c, hc⟩ : Fin N) 1 := by
  rw [rowVec_cons hc, rowVec_nil, add_zero]

theorem rowVec_two {N c c' : ℕ} (hc : c < N) (hc' : c' < N) :
    rowVec N [(c, 1), (c', -1)] = Pi.single (⟨c, hc⟩ : Fin N) 1 - Pi.single (⟨c', hc'⟩ : Fin N) 1 := by
  rw [rowVec_cons hc, rowVec_cons hc', rowVec_nil, add_zero, Pi.single_neg, sub_eq_add_neg]

theorem rowVec_three {N c c' c'' : ℕ} (hc : c < N) (hc' : c' < N) (hc'' : c'' < N) :
    rowVec N [(c, 1), (c', -1), (c'', -1)] =
      Pi.single (⟨c, hc⟩ : Fin N) 1 - Pi.single (⟨c', hc'⟩ : Fin N) 1 - Pi.single (⟨c'', hc''⟩ : Fin N) 1 := by
  rw [rowVec_cons hc, rowVec_cons hc', rowVec_cons hc'', rowVec_nil, add_zero, Pi.single_neg, Pi.single_neg]
  abel

end Rows

/-! ## The three basic correspondences between abstract generators and model rows -/

section Dict

variable {G : Type} [Group G] [DecidableEq G] {E : GroupEnum G} {n : ℕ}

/-- **(one symbol)** the abstract generator `single t 1` ↔ the one-term row `[(col s, 1)]` (relation (V)). -/
theorem colEquiv_row1 {s : SNFCert.BC.Sym} {t : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n) (h : Rel E n s t) :
    colEquiv E n (Finsupp.single t 1) =
      rowVec (E.tab.symbols n).length [(GTab.colOf (E.tab.symbols n) s, 1)] := by
  rw [colEquiv_single hs h, rowVec_one (colOf_lt E hs)]

/-- **(two symbols)** `single t 1 - single t' 1` ↔ the row `[(col s, 1), (col s', -1)]` (relations (C), (4.1)). -/
theorem colEquiv_row2 {s s' : SNFCert.BC.Sym} {t t' : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n)
    (hs' : s' ∈ E.tab.symbols n) (h : Rel E n s t) (h' : Rel E n s' t') :
    colEquiv E n (Finsupp.single t 1 - Finsupp.single t' 1) =
      rowVec (E.tab.symbols n).length
        [(GTab.colOf (E.tab.symbols n) s, 1), (GTab.colOf (E.tab.symbols n) s', -1)] := by
  rw [map_sub, colEquiv_single hs h, colEquiv_single hs' h', rowVec_two (colOf_lt E hs) (colOf_lt E hs')]

/-- **(three symbols)** `single t 1 - single t₁ 1 - single t₂ 1` ↔ the base row of (B2). -/
theorem colEquiv_row3 {s s₁ s₂ : SNFCert.BC.Sym} {t t₁ t₂ : Thm52.Sym G n} (hs : s ∈ E.tab.symbols n)
    (hs₁ : s₁ ∈ E.tab.symbols n) (hs₂ : s₂ ∈ E.tab.symbols n)
    (h : Rel E n s t) (h₁ : Rel E n s₁ t₁) (h₂ : Rel E n s₂ t₂) :
    colEquiv E n (Finsupp.single t 1 - Finsupp.single t₁ 1 - Finsupp.single t₂ 1) =
      rowVec (E.tab.symbols n).length
        [(GTab.colOf (E.tab.symbols n) s, 1), (GTab.colOf (E.tab.symbols n) s₁, -1),
         (GTab.colOf (E.tab.symbols n) s₂, -1)] := by
  rw [map_sub, map_sub, colEquiv_single hs h, colEquiv_single hs₁ h₁, colEquiv_single hs₂ h₂,
    rowVec_three (colOf_lt E hs) (colOf_lt E hs₁) (colOf_lt E hs₂)]

end Dict

end SNFCert.Roadmap.RelBridge

#print axioms SNFCert.Roadmap.RelBridge.colEquiv_row3
#print axioms SNFCert.Roadmap.RelBridge.colEquiv_single_symAt
