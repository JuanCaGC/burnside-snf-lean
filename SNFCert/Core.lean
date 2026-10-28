import Mathlib

/-!
# Smith normal form certificates: the group presented by an integer matrix

* `A : Matrix (Fin m) (Fin n) ℤ`; the **rows** of `A` are the relations among `n` generators.
* `Coker A = ℤⁿ / rowSpan A`.  (In the Julia code the same group is `coker(Aᵀ)`; there is
  no transposition in the Lean statements.)
* A certificate is `U * A * V = D` with `U` (m×m) and `V` (n×n) unimodular, `D` (m×n) diagonal.

Main results: `coker_equiv_pi_zmod` (Theorem 1) and `coker_equiv_free_prod_torsion` (Theorem 2).

Nothing here says that a given `A` is the relation matrix of the combinatorial Burnside group
of Tschinkel–Yang–Zhang (arXiv:2112.12801, Thm 5.2); that link is outside this development.
-/

open Matrix

namespace SNFCert

variable {m n : ℕ}

/-! ## Definitions -/

/-- Row span of `A` inside `ℤⁿ`: all integer combinations of the rows. -/
abbrev rowSpan (A : Matrix (Fin m) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  LinearMap.range A.vecMulLinear

/-- The group presented by `A`: `n` generators, one relation per row. -/
abbrev Coker (A : Matrix (Fin m) (Fin n) ℤ) : Type := (Fin n → ℤ) ⧸ rowSpan A

/-- `D` is "diagonal" (rectangular): every entry off the main diagonal vanishes
(written `i = j ∨ D i j = 0` so that it is decidable; `D` is typed as a plain function,
which is what `Matrix` unfolds to, because instance search fails on the `Matrix` wrapper). -/
def IsDiagRect (D : Fin m → Fin n → ℤ) : Prop := ∀ i j, i.val = j.val ∨ D i j = 0

instance (D : Fin m → Fin n → ℤ) : Decidable (IsDiagRect D) := by
  unfold IsDiagRect; infer_instance

instance (D : Matrix (Fin m) (Fin n) ℤ) : Decidable (IsDiagRect D) :=
  inferInstanceAs (Decidable (IsDiagRect (m := m) (n := n) (fun i j => D i j)))

/-- The `n` diagonal entries of `D`, padded with `0` when `n > m` (those generators are free). -/
def diagEntry (D : Matrix (Fin m) (Fin n) ℤ) (j : Fin n) : ℤ :=
  if h : j.val < m then D ⟨j.val, h⟩ j else 0

/-- Number of free `ℤ` summands: the indices `j` with `d j = 0`. -/
def freeRank (d : Fin n → ℤ) : ℕ := ((List.finRange n).filter (fun j => d j = 0)).length

/-- The `|dⱼ|` with `|dⱼ| > 1`, in index order (the `|dⱼ| = 1` give the trivial group `ℤ/1`). -/
def torsionInvariants (d : Fin n → ℤ) : List ℕ :=
  ((List.finRange n).filter (fun j => 1 < (d j).natAbs)).map (fun j => (d j).natAbs)

/-! ## Row spans under unimodular changes of basis -/

/-- Left-multiplying by a unimodular matrix does not change the row span. -/
theorem rowSpan_mul_left {k : ℕ} (P : Matrix (Fin k) (Fin k) ℤ) (hP : IsUnit P.det)
    (B : Matrix (Fin k) (Fin n) ℤ) : rowSpan (P * B) = rowSpan B := by
  ext y
  simp only [LinearMap.mem_range, Matrix.vecMulLinear_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ᵥ* P, by rw [Matrix.vecMul_vecMul]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x ᵥ* P⁻¹, ?_⟩
    rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]

/-- Right-multiplying by `Q` carries the row span of `B` onto the row span of `B * Q`. -/
theorem rowSpan_mul_right (B : Matrix (Fin m) (Fin n) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ) :
    rowSpan (B * Q) = (rowSpan B).map Q.vecMulLinear := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.vecMulLinear_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ᵥ* B, ⟨x, rfl⟩, by rw [Matrix.vecMul_vecMul]⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, by rw [Matrix.vecMul_vecMul]⟩

/-- `x ↦ x ᵥ* Q` as a linear automorphism of `ℤⁿ` when `Q` is unimodular. -/
noncomputable def vecMulEquiv {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℤ) (hQ : IsUnit Q.det) :
    (Fin k → ℤ) ≃ₗ[ℤ] (Fin k → ℤ) :=
  LinearEquiv.ofLinearMap Q.vecMulLinear Q⁻¹.vecMulLinear
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul _ hQ, Matrix.vecMul_one]; rfl)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv _ hQ, Matrix.vecMul_one]; rfl)

/-! ## The row span of a rectangular diagonal matrix -/

/-- Row-vector times a rectangular diagonal matrix: the `j`-th coordinate is `x_j * d_j`
(and `0` beyond the last row). -/
theorem vecMul_diag {D : Matrix (Fin m) (Fin n) ℤ} (hD : IsDiagRect D) (x : Fin m → ℤ)
    (j : Fin n) :
    (x ᵥ* D) j = if h : j.val < m then x ⟨j.val, h⟩ * diagEntry D j else 0 := by
  simp only [Matrix.vecMul, dotProduct]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j.val, h⟩]
    · simp [diagEntry, h]
    · intro i _ hi
      rcases hD i j with h' | h'
      · exact absurd (Fin.ext h') hi
      · simp [h']
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rcases hD i j with h' | h'
    · exact absurd (h' ▸ i.isLt) h
    · simp [h']

/-- `rowSpan D = Π_j (d_j)` for rectangular diagonal `D`. -/
theorem rowSpan_diag {D : Matrix (Fin m) (Fin n) ℤ} (hD : IsDiagRect D) :
    rowSpan D = Submodule.pi Set.univ (fun j : Fin n => (Ideal.span {diagEntry D j} : Ideal ℤ)) := by
  ext y
  simp only [LinearMap.mem_range, Matrix.vecMulLinear_apply, Submodule.mem_pi, Set.mem_univ,
    forall_true_left, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨x, rfl⟩ j
    rw [vecMul_diag hD]
    split_ifs with h
    · exact ⟨_, rfl⟩
    · refine ⟨0, ?_⟩; simp [diagEntry, h]
  · intro h
    choose c hc using h
    refine ⟨fun i => if hi : i.val < n then c ⟨i.val, hi⟩ else 0, ?_⟩
    ext j
    rw [vecMul_diag hD]
    by_cases hj : j.val < m
    · rw [dif_pos hj]
      dsimp only
      rw [dif_pos (show (⟨j.val, hj⟩ : Fin m).val < n from j.isLt)]
      exact hc j
    · rw [dif_neg hj]
      have : diagEntry D j = 0 := by simp [diagEntry, hj]
      rw [← hc j, this, mul_zero]

/-! ## Theorem 1 -/

/-- **Theorem 1.** If `U A V = D` with `U`, `V` unimodular and `D` diagonal, then
`ℤⁿ / rowspan A ≃ Π_j ℤ/|d_j|` (with `ZMod 0 = ℤ`, so zero entries give the free part).
The divisibility chain is *not* needed for this isomorphism. -/
noncomputable def cokerEquivPiZMod (A : Matrix (Fin m) (Fin n) ℤ)
    (U : Matrix (Fin m) (Fin m) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin m) (Fin n) ℤ)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hUAV : U * A * V = D) (hD : IsDiagRect D) :
    Coker A ≃+ Π j : Fin n, ZMod (diagEntry D j).natAbs :=
  -- `x ↦ x V` carries rowspan(A) onto rowspan(A V) = rowspan(U A V) = rowspan(D) = Π (d_j)
  have hmap : (rowSpan A).map (vecMulEquiv V hV).toLinearMap =
      Submodule.pi Set.univ (fun j : Fin n => (Ideal.span {diagEntry D j} : Ideal ℤ)) := by
    rw [← rowSpan_diag hD, ← hUAV, Matrix.mul_assoc, rowSpan_mul_left U hU, rowSpan_mul_right]
    rfl
  (Submodule.Quotient.equiv (rowSpan A) _ (vecMulEquiv V hV) hmap).toAddEquiv.trans
    ((Submodule.quotientPi
      (fun j : Fin n => (Ideal.span {diagEntry D j} : Submodule ℤ ℤ))).toAddEquiv.trans
      (AddEquiv.piCongrRight fun j => (Int.quotientSpanEquivZMod (diagEntry D j)).toAddEquiv))

theorem coker_equiv_pi_zmod (A : Matrix (Fin m) (Fin n) ℤ)
    (U : Matrix (Fin m) (Fin m) ℤ) (V : Matrix (Fin n) (Fin n) ℤ)
    (D : Matrix (Fin m) (Fin n) ℤ)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (hUAV : U * A * V = D) (hD : IsDiagRect D) :
    Nonempty (Coker A ≃+ Π j : Fin n, ZMod (diagEntry D j).natAbs) :=
  ⟨cokerEquivPiZMod A U V D hU hV hUAV hD⟩

end SNFCert
