import SNFCert.Core

/-!
# Isomorphism of two presented groups from an explicit integer certificate (task R4, step 5)

`A₁ : m × n`, `A₂ : m' × n'` are integer matrices; the **rows** are the relations
(as everywhere in this repository, `Coker A = ℤⁿ / rowSpan A`).  A homomorphism `ℤⁿ → ℤⁿ'` is
`x ↦ x * Q` (row vectors).  An explicit isomorphism `Coker A₁ ≃+ Coker A₂` is certified by six
integer matrices and four equations, all of which a kernel `decide` can check:

* `Q : n × n'`, `R : n' × n`           — the maps `x ↦ xQ`, `y ↦ yR` on generators,
* `P₁ : m × m'`, `P₂ : m' × m`          — they send relations to consequences of relations:
  `A₁ Q = P₁ A₂`  (each relation of `A₁`, pushed by `Q`, is an integer combination of the rows of `A₂`),
  `A₂ R = P₂ A₁`,
* `M : n' × m'`, `N : n × m`            — they are inverse to each other modulo relations:
  `R Q = 1 + M A₂`, `Q R = 1 + N A₁`.

This is the matrix form of "`Q`, `R` induce mutually inverse maps on the quotients".
It is used to make the isomorphism between the group presented by the Theorem 5.2 matrix and
`BCModel 2 E` an *explicit* one (`Q` = the map induced by the paper's `Ψ` followed by the passage to
conjugacy-class representatives).
-/

open Matrix

namespace SNFCert.Roadmap

variable {m n m' n' : ℕ}

/-- The map of cokernels induced by `x ↦ x * Q`, when `A₁ * Q = P * A₂`. -/
def cokerMap (A₁ : Matrix (Fin m) (Fin n) ℤ) (A₂ : Matrix (Fin m') (Fin n') ℤ)
    (Q : Matrix (Fin n) (Fin n') ℤ) (P : Matrix (Fin m) (Fin m') ℤ) (h : A₁ * Q = P * A₂) :
    Coker A₁ →ₗ[ℤ] Coker A₂ :=
  Submodule.mapQ (rowSpan A₁) (rowSpan A₂) Q.vecMulLinear (by
    rintro x ⟨y, rfl⟩
    refine ⟨y ᵥ* P, ?_⟩
    simp [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, h])

theorem cokerMap_mk (A₁ : Matrix (Fin m) (Fin n) ℤ) (A₂ : Matrix (Fin m') (Fin n') ℤ)
    (Q : Matrix (Fin n) (Fin n') ℤ) (P : Matrix (Fin m) (Fin m') ℤ) (h : A₁ * Q = P * A₂)
    (x : Fin n → ℤ) :
    cokerMap A₁ A₂ Q P h (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x ᵥ* Q) := by
  simp [cokerMap, Matrix.vecMulLinear_apply]

/-- **Explicit isomorphism of presented groups** from a certificate (see the module docstring). -/
def cokerEquivOfCert (A₁ : Matrix (Fin m) (Fin n) ℤ) (A₂ : Matrix (Fin m') (Fin n') ℤ)
    (Q : Matrix (Fin n) (Fin n') ℤ) (R : Matrix (Fin n') (Fin n) ℤ)
    (P₁ : Matrix (Fin m) (Fin m') ℤ) (P₂ : Matrix (Fin m') (Fin m) ℤ)
    (M : Matrix (Fin n') (Fin m') ℤ) (N : Matrix (Fin n) (Fin m) ℤ)
    (h1 : A₁ * Q = P₁ * A₂) (h2 : A₂ * R = P₂ * A₁)
    (h3 : R * Q = 1 + M * A₂) (h4 : Q * R = 1 + N * A₁) : Coker A₁ ≃+ Coker A₂ :=
  (LinearEquiv.ofLinearMap (cokerMap A₁ A₂ Q P₁ h1) (cokerMap A₂ A₁ R P₂ h2)
    (by
      apply Submodule.linearMap_qext
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, cokerMap_mk, LinearMap.id_comp,
        Matrix.vecMul_vecMul, h3]
      rw [Submodule.Quotient.eq]
      refine ⟨x ᵥ* M, ?_⟩
      simp [Matrix.vecMul_vecMul, Matrix.vecMul_add])
    (by
      apply Submodule.linearMap_qext
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, cokerMap_mk, LinearMap.id_comp,
        Matrix.vecMul_vecMul, h4]
      rw [Submodule.Quotient.eq]
      refine ⟨x ᵥ* N, ?_⟩
      simp [Matrix.vecMul_vecMul, Matrix.vecMul_add])).toAddEquiv

end SNFCert.Roadmap
