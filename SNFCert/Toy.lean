import Mathlib

/-!
# Phase 0 toy: a 2x2 cokernel isomorphism

`A = [[2,4],[6,8]]`, `U A V = D = diag(2,4)`, with explicit unimodular `U`, `V`.
The group is `Z^2 / rowspan(A)`, where `rowspan(A) = range (x ↦ x ᵥ* A)`.

This is a feasibility spike, NOT the Phase 1 theorem. The two helper lemmas are the
mechanism that will generalize (square unimodular matrices, any size).
-/

open Matrix

namespace SNFCert.Toy

/-- Row span of `A` as a submodule of `Z^n`: all integer combinations of the rows. -/
abbrev rowSpan {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  LinearMap.range A.vecMulLinear

def A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 4; 6, 8]
def U : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 3, -1]
def V : Matrix (Fin 2) (Fin 2) ℤ := !![1, -2; 0, 1]
def D : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 4]

theorem UAV : U * A * V = D := by decide +kernel
theorem detU : U.det = -1 := by decide +kernel
theorem detV : V.det = 1 := by decide +kernel

/-- Left-multiplying by a unimodular matrix does not change the row span. -/
theorem rowSpan_mul_left {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℤ) (hP : IsUnit P.det)
    (B : Matrix (Fin m) (Fin n) ℤ) : rowSpan (P * B) = rowSpan B := by
  ext y
  simp only [LinearMap.mem_range, Matrix.vecMulLinear_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ᵥ* P, by rw [Matrix.vecMul_vecMul]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x ᵥ* P⁻¹, ?_⟩
    rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP,
      Matrix.one_mul]

/-- Right-multiplying by `Q` carries the row span of `B` onto the row span of `B * Q`. -/
theorem rowSpan_mul_right {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ) :
    rowSpan (B * Q) = (rowSpan B).map Q.vecMulLinear := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.vecMulLinear_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ᵥ* B, ⟨x, rfl⟩, by rw [Matrix.vecMul_vecMul]⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, by rw [Matrix.vecMul_vecMul]⟩

/-- `x ↦ x ᵥ* Q` as a linear automorphism of `Z^n` when `Q` is unimodular. -/
noncomputable def vecMulEquiv {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (hQ : IsUnit Q.det) :
    (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
  LinearEquiv.ofLinearMap Q.vecMulLinear Q⁻¹.vecMulLinear
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul _ hQ, Matrix.vecMul_one]; rfl)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv _ hQ, Matrix.vecMul_one]; rfl)

/-- The row span of a diagonal matrix is the product of the ideals `(d i)`. -/
theorem rowSpan_diagonal {n : ℕ} (d : Fin n → ℤ) :
    rowSpan (Matrix.diagonal d) = Submodule.pi Set.univ (fun i => Ideal.span {d i}) := by
  ext y
  simp only [LinearMap.mem_range, Matrix.vecMulLinear_apply, Submodule.mem_pi, Set.mem_univ,
    forall_true_left, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨x, rfl⟩ i
    simp [Matrix.vecMul_diagonal]
  · intro h
    choose c hc using h
    exact ⟨c, by ext i; simp [Matrix.vecMul_diagonal, hc i, mul_comm]⟩

theorem D_eq : D = Matrix.diagonal (![2, 4] : Fin 2 → ℤ) := by decide +kernel

/-- The toy: `Z^2 / rowspan(A) ≃ Z/2 × Z/4` (as `Π i : Fin 2, ZMod |d i|`). -/
noncomputable def toyEquiv :
    ((Fin 2 → ℤ) ⧸ rowSpan A) ≃+ Π i : Fin 2, ZMod ((![2, 4] : Fin 2 → ℤ) i).natAbs := by
  -- 1. `x ↦ x V` carries rowspan(A) onto rowspan(A V) = rowspan(U A V) = rowspan(D).
  have hmap : (rowSpan A).map (vecMulEquiv V (by rw [detV]; simp)).toLinearMap =
      Submodule.pi Set.univ (fun i => Ideal.span {((![2, 4] : Fin 2 → ℤ) i)}) := by
    rw [← rowSpan_diagonal, ← D_eq, ← UAV, Matrix.mul_assoc,
      rowSpan_mul_left U (by rw [detU]; simp), rowSpan_mul_right]
    rfl
  let e1 := Submodule.Quotient.equiv (rowSpan A) _ (vecMulEquiv V (by rw [detV]; simp)) hmap
  -- 2. quotient of a product = product of quotients; 3. `Z/(d) ≃ ZMod |d|`.
  let e2 := Submodule.quotientPi (fun i : Fin 2 => (Ideal.span {((![2, 4] : Fin 2 → ℤ) i)} : Submodule ℤ ℤ))
  exact (e1.trans e2).toAddEquiv.trans
    (AddEquiv.piCongrRight fun i => (Int.quotientSpanEquivZMod ((![2, 4] : Fin 2 → ℤ) i)).toAddEquiv)

end SNFCert.Toy
