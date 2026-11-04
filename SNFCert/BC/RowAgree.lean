import SNFCert.Presentation

/-!
# A cheap kernel check that two lists of sparse rows give the same relation matrix (task C7)

`denseRows n rows = denseRows n rows'` evaluates `n` coefficients for every row (S₄: 542 × 107 on each side, 75 s and
≈ 4 GB in the kernel).  Two sparse rows have the same coefficients everywhere iff they agree on the columns that occur
in one of them (all other coefficients are `0`); `SparseRow.agree` checks exactly that.
-/

namespace SNFCert

theorem SparseRow.coeff_eq_zero_of_not_mem (r : SparseRow) (j : ℕ) (h : j ∉ r.map Prod.fst) :
    r.coeff j = 0 := by
  unfold SparseRow.coeff
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have : p.1 ≠ j := fun e => h (List.mem_map.mpr ⟨p, hp, e⟩)
  simp [this]

/-- The rows have equal coefficients at every column occurring in either of them. -/
def SparseRow.agree (r a : SparseRow) : Bool :=
  (r.map Prod.fst ++ a.map Prod.fst).all fun j => r.coeff j == a.coeff j

theorem SparseRow.agree_sound {r a : SparseRow} (h : r.agree a = true) (j : ℕ) :
    r.coeff j = a.coeff j := by
  by_cases hj : j ∈ r.map Prod.fst ++ a.map Prod.fst
  · unfold SparseRow.agree at h
    have := List.all_eq_true.mp h j hj
    simpa using this
  · rw [List.mem_append, not_or] at hj
    rw [SparseRow.coeff_eq_zero_of_not_mem r j hj.1, SparseRow.coeff_eq_zero_of_not_mem a j hj.2]

/-- Row-wise agreement of two lists of rows (same length). -/
def rowsAgree : List SparseRow → List SparseRow → Bool
  | [], [] => true
  | r :: rs, a :: as => r.agree a && rowsAgree rs as
  | _, _ => false

theorem rowsAgree_coeff : ∀ {rs as : List SparseRow}, rowsAgree rs as = true →
    ∀ i j, (rs.getD i []).coeff j = (as.getD i []).coeff j
  | [], [], _, i, j => by simp
  | r :: rs, a :: as, h, 0, j => by
    simp only [rowsAgree, Bool.and_eq_true] at h
    simpa using SparseRow.agree_sound h.1 j
  | r :: rs, a :: as, h, i + 1, j => by
    simp only [rowsAgree, Bool.and_eq_true] at h
    simpa using rowsAgree_coeff h.2 i j
  | [], _ :: _, h, _, _ => by simp [rowsAgree] at h
  | _ :: _, [], h, _, _ => by simp [rowsAgree] at h

theorem relMatrix_eq_of_rowsAgree {m n : ℕ} {rs as : List SparseRow} (h : rowsAgree rs as = true) :
    relMatrix m n rs = relMatrix m n as := by
  ext i j
  exact rowsAgree_coeff h i j

end SNFCert
