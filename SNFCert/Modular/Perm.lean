import SNFCert.Modular.Action

/-!
# Permutation matrices: cheap Certificate A

The action of `GL_r(𝔽_p)` on the symbols is by permutations `σ` (`e_β ↦ e_{σ β}`).  With
`permMat σ r c = if c = σ r then 1 else 0` (so `e_r ᵥ* permMat σ = e_{σ r}`), the matrix identity
`R * permMat σ = permMat π * R` is equivalent (for a bijection `σ` with inverse `τ`) to the *entrywise* statement
`R r (τ c) = R (π r) c`, which is linear in the size of `R` and cheap for the kernel (no matrix products).
-/

open Matrix

namespace SNFCert.Modular

variable {m n : ℕ}

/-- permutation matrix: `e_r ᵥ* permMat σ = e_{σ r}`. -/
def permMat (σ : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun r c => if c = σ r then 1 else 0

theorem mul_permMat (A : Matrix (Fin m) (Fin n) ℤ) (σ τ : Fin n → Fin n) (hτσ : ∀ k, τ (σ k) = k)
    (hστ : ∀ c, σ (τ c) = c) (r : Fin m) (c : Fin n) : (A * permMat σ) r c = A r (τ c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ c)]
  · simp [permMat, hστ]
  · intro k _ hk
    have : c ≠ σ k := fun h => hk (by rw [h, hτσ])
    simp [permMat, this]
  · simp

theorem permMat_mul (A : Matrix (Fin m) (Fin n) ℤ) (π : Fin m → Fin m) (r : Fin m) (c : Fin n) :
    (permMat π * A) r c = A (π r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π r)]
  · simp [permMat]
  · intro k _ hk
    simp [permMat, hk]
  · simp

/-- **Cheap Certificate A.**  `σ` bijective (inverse `τ`), `π` a permutation of the relation rows such that
row `r` of `R`, moved by `σ`, is row `π r` of `R`:  `R r (τ c) = R (π r) c`. -/
theorem certA_of_perm (R : Matrix (Fin m) (Fin n) ℤ) (σ τ : Fin n → Fin n) (π : Fin m → Fin m)
    (hτσ : ∀ k, τ (σ k) = k) (hστ : ∀ c, σ (τ c) = c) (h : ∀ r c, R r (τ c) = R (π r) c) :
    R * permMat σ = permMat π * R := by
  ext r c
  rw [mul_permMat R σ τ hτσ hστ, permMat_mul, h]

theorem permMat_mul_permMat (σ τ : Fin n → Fin n) (hτσ : ∀ k, τ (σ k) = k) :
    permMat σ * permMat τ = 1 := by
  ext r c
  rw [permMat_mul]
  by_cases h : c = r
  · simp [permMat, hτσ, Matrix.one_apply, h]
  · simp [permMat, hτσ, h, Ne.symm h]

/-- reduction of a permutation matrix mod `ℓ` acts on the left by re-indexing the rows. -/
theorem permMat_map_mul {K : Type*} [Field K] {d : ℕ} (σ : Fin n → Fin n) (Q : Matrix (Fin n) (Fin d) K)
    (r : Fin n) (c : Fin d) :
    ((permMat σ).map (Int.castRingHom K) * Q) r c = Q (σ r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
  · simp [permMat]
  · intro k _ hk
    simp [permMat, hk]
  · simp

end SNFCert.Modular
