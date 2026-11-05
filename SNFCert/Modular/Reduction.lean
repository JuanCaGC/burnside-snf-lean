import SNFCert.Core

/-!
# Reduction certificate (soundness): `M ⊗ 𝔽_ℓ` as an explicit `d`-dimensional space

Let `R : Matrix (Fin m) (Fin n) ℤ` be the relation matrix (`M = Coker R`), `K` a field (we use `ZMod ℓ`) and
`Rₖ = R.map (↑)` its reduction.  `M ⊗ K = Kⁿ ⧸ rowSpan Rₖ` (right exactness of `⊗`; not formalised here — we work
with the quotient `Kⁿ ⧸ rowSpan Rₖ` directly, which is what the checkers compute).

**Certificate.**  `Q : n × d`, `S : d × n`, `Z : n × m` over `K` with
  * `Rₖ * Q = 0`          (relations die),
  * `S * Q = 1`            (`v ↦ v ᵥ* Q` is onto),
  * `1 - Q * S = Z * Rₖ`   (everything in the kernel is a combination of relations).
Then `v ↦ v ᵥ* Q` induces a linear isomorphism `reductionEquiv : Kⁿ ⧸ rowSpan Rₖ ≃ₗ[K] K^d`, and if
`Pₖ * Q = Q * A` (the permutation matrix `P` acts on `Kⁿ` by `v ↦ v ᵥ* P`) it intertwines the induced action with
`u ↦ u ᵥ* A`, i.e. `x ↦ Aᵀ *ᵥ x` in column convention.
-/

open Matrix

namespace SNFCert.Modular

variable {K : Type*} [Field K] {m n d : ℕ}

/-- row span of a matrix over `K`. -/
abbrev rowSpanK (Rk : Matrix (Fin m) (Fin n) K) : Submodule K (Fin n → K) := LinearMap.range Rk.vecMulLinear

theorem reduction_ker (Rk : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin d) K)
    (S : Matrix (Fin d) (Fin n) K) (Z : Matrix (Fin n) (Fin m) K)
    (hRQ : Rk * Q = 0) (hker : (1 : Matrix (Fin n) (Fin n) K) - Q * S = Z * Rk) :
    rowSpanK Rk = LinearMap.ker Q.vecMulLinear := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.vecMulLinear_apply]
  constructor
  · rintro ⟨x, rfl⟩
    rw [Matrix.vecMul_vecMul, hRQ, Matrix.vecMul_zero]
  · intro hv
    refine ⟨v ᵥ* Z, ?_⟩
    have h1 : v ᵥ* (1 - Q * S) = v := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul, sub_zero]
    rw [Matrix.vecMul_vecMul, ← hker, h1]

theorem reduction_surj (Q : Matrix (Fin n) (Fin d) K) (S : Matrix (Fin d) (Fin n) K) (hSQ : S * Q = 1) :
    Function.Surjective Q.vecMulLinear := by
  intro u
  exact ⟨u ᵥ* S, by simp [Matrix.vecMul_vecMul, hSQ]⟩

/-- **Reduction certificate, soundness.**
REVIEW: `Rk` = relation matrix reduced mod the prime; `Kⁿ ⧸ rowSpanK Rk` is `M ⊗ 𝔽_ℓ` (`M = Coker R`).  The three hypotheses
`Rk * Q = 0`, `S * Q = 1`, `1 - Q * S = Z * Rk` say: `v ↦ v ᵥ* Q` kills the relations, is onto `K^d`, and has kernel exactly the
relation space.  Conclusion: `M ⊗ 𝔽_ℓ` is explicitly `K^d`; `reductionEquiv_equivariant` says an action matrix `P` with
`P * Q = Q * A` acts as `x ↦ Aᵀ *ᵥ x` (column convention). -/
noncomputable def reductionEquiv (Rk : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin d) K)
    (S : Matrix (Fin d) (Fin n) K) (Z : Matrix (Fin n) (Fin m) K)
    (hRQ : Rk * Q = 0) (hSQ : S * Q = 1) (hker : (1 : Matrix (Fin n) (Fin n) K) - Q * S = Z * Rk) :
    ((Fin n → K) ⧸ rowSpanK Rk) ≃ₗ[K] (Fin d → K) :=
  (Submodule.quotEquivOfEq _ _ (reduction_ker Rk Q S Z hRQ hker)).trans
    (LinearMap.quotKerEquivOfSurjective _ (reduction_surj Q S hSQ))

@[simp] theorem reductionEquiv_mk (Rk : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin d) K)
    (S : Matrix (Fin d) (Fin n) K) (Z : Matrix (Fin n) (Fin m) K)
    (hRQ : Rk * Q = 0) (hSQ : S * Q = 1) (hker : (1 : Matrix (Fin n) (Fin n) K) - Q * S = Z * Rk)
    (v : Fin n → K) :
    reductionEquiv Rk Q S Z hRQ hSQ hker (Submodule.Quotient.mk v) = v ᵥ* Q := by
  simp [reductionEquiv, LinearMap.quotKerEquivOfSurjective]

/-- the permutation / action matrix `P` preserves the (reduced) relation space when `Rₖ * P = X * Rₖ` -/
theorem rowSpanK_stable (Rk : Matrix (Fin m) (Fin n) K) (P : Matrix (Fin n) (Fin n) K)
    (X : Matrix (Fin m) (Fin m) K) (h : Rk * P = X * Rk) {v : Fin n → K} (hv : v ∈ rowSpanK Rk) :
    v ᵥ* P ∈ rowSpanK Rk := by
  obtain ⟨x, rfl⟩ := hv
  refine ⟨x ᵥ* X, ?_⟩
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← h]

/-- **Equivariance.**  Under `reductionEquiv`, the map induced by `P` on `Kⁿ ⧸ rowSpan Rₖ` is `x ↦ Aᵀ *ᵥ x`
whenever `P * Q = Q * A`. -/
theorem reductionEquiv_equivariant (Rk : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin d) K)
    (S : Matrix (Fin d) (Fin n) K) (Z : Matrix (Fin n) (Fin m) K)
    (hRQ : Rk * Q = 0) (hSQ : S * Q = 1) (hker : (1 : Matrix (Fin n) (Fin n) K) - Q * S = Z * Rk)
    (P : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin m) (Fin m) K) (hX : Rk * P = X * Rk)
    (A : Matrix (Fin d) (Fin d) K) (hA : P * Q = Q * A) (x : (Fin n → K) ⧸ rowSpanK Rk) :
    reductionEquiv Rk Q S Z hRQ hSQ hker
        (Submodule.mapQ (rowSpanK Rk) (rowSpanK Rk) P.vecMulLinear
          (fun _ hv => rowSpanK_stable Rk P X hX hv) x)
      = Aᵀ *ᵥ reductionEquiv Rk Q S Z hRQ hSQ hker x := by
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    have e1 : Submodule.mapQ (rowSpanK Rk) (rowSpanK Rk) P.vecMulLinear
        (fun _ hv => rowSpanK_stable Rk P X hX hv) (Submodule.Quotient.mk v)
        = Submodule.Quotient.mk (v ᵥ* P) := rfl
    rw [e1, reductionEquiv_mk, reductionEquiv_mk, Matrix.mulVec_transpose,
      Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hA]

end SNFCert.Modular
