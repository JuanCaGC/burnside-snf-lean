import Mathlib

/-!
# Certificate B (soundness): invariant subspaces / submodule chains over a field

Column-vector convention.  A representation of a group is given on generators by matrices `ρ i : Matrix (Fin d) (Fin d) K`.

* `colSpan_invariant`: if `ρ * B = B * X` then the column span of `B` is `ρ`-stable (this is the statement
  "`ρ_g B = B X_g`" of the certificate).
* A chain is given by an invertible `T` (columns = adapted basis) and a block index `blk c` for every column `c`:
  `U_j = span {columns c with blk c < j}`.  If `ρ i * T = T * S i` with `S i` block upper triangular
  (`S i r c = 0` whenever `blk c < blk r`), every `U_j` is `ρ i`-stable, the `U_j` increase with `j`, and
  `finrank U_j = #{c | blk c < j}`; hence the dimensions of the successive quotients add up
  (`finrank_chainSub_succ`) to `d`.

This proves that the *data* checked by `scripts/modcert/cert_b.py` (and, for the instances in `Modular/Data`, by
`decide +kernel`) really gives a chain of submodules with the claimed dimensions.  Irreducibility of the factors
(Norton) is in `SNFCert/Modular/Norton.lean` (if present); it is NOT part of this file.
-/

open Matrix

namespace SNFCert.Modular

variable {K : Type*} [Field K] {d k : ℕ}

/-- column span of `B`. -/
abbrev colSpan (B : Matrix (Fin d) (Fin k) K) : Submodule K (Fin d → K) := LinearMap.range B.mulVecLin

theorem colSpan_invariant {ρ : Matrix (Fin d) (Fin d) K} {B : Matrix (Fin d) (Fin k) K}
    {X : Matrix (Fin k) (Fin k) K} (h : ρ * B = B * X) {x : Fin d → K} (hx : x ∈ colSpan B) :
    ρ *ᵥ x ∈ colSpan B := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨X *ᵥ y, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← h]

/-- the `j`-th member of the chain: the span of the columns of `T` whose block index is `< j`.
REVIEW: `T` is an invertible change of basis whose columns are grouped into consecutive blocks (`blk c` = block of column `c`);
`chainSub T blk j` is the span of the first `j` blocks.  `chainSub_invariant` says: if `ρ * T = T * S` with `S` block *upper*
triangular (`S r c = 0` when the block of `c` is below the block of `r`), each `chainSub T blk j` is `ρ`-stable (the lines
`ρ_g B_i = B_i X_{g,i}` of Certificate B); `finrank_chainSub` says its dimension is the number of columns in the first `j` blocks. -/
def chainSub (T : Matrix (Fin d) (Fin d) K) (blk : Fin d → ℕ) (j : ℕ) : Submodule K (Fin d → K) :=
  Submodule.span K (Set.range fun c : {c : Fin d // blk c < j} => fun r => T r c.1)

theorem chainSub_mono (T : Matrix (Fin d) (Fin d) K) (blk : Fin d → ℕ) {i j : ℕ} (hij : i ≤ j) :
    chainSub T blk i ≤ chainSub T blk j := by
  apply Submodule.span_mono
  rintro _ ⟨⟨c, hc⟩, rfl⟩
  exact ⟨⟨c, lt_of_lt_of_le hc hij⟩, rfl⟩

/-- Block upper triangularity of `S = T⁻¹ ρ T` makes every `chainSub j` stable under `ρ`. -/
theorem chainSub_invariant {ρ T S : Matrix (Fin d) (Fin d) K} (blk : Fin d → ℕ)
    (h : ρ * T = T * S) (hS : ∀ r c, blk c < blk r → S r c = 0) (j : ℕ)
    {x : Fin d → K} (hx : x ∈ chainSub T blk j) : ρ *ᵥ x ∈ chainSub T blk j := by
  -- it suffices to check on the spanning columns
  have key : ∀ c : {c : Fin d // blk c < j}, ρ *ᵥ (fun r => T r c.1) ∈ chainSub T blk j := by
    intro ⟨c, hc⟩
    have hcol : ρ *ᵥ (fun r => T r c) = ∑ r : Fin d, S r c • (fun s => T s r) := by
      ext s
      have := congrFun (congrFun h s) c
      simp only [Matrix.mul_apply] at this
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [this]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hcol]
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hr : blk r < j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
    · have : S r c = 0 := hS r c (by omega)
      simp [this]
  have hmap : (chainSub T blk j) ≤ (chainSub T blk j).comap ρ.mulVecLin := by
    unfold chainSub
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact key c
  exact hmap hx

/-- an invertible matrix has linearly independent columns, hence every sub-family does. -/
theorem finrank_chainSub {T Tinv : Matrix (Fin d) (Fin d) K} (hT : T * Tinv = 1) (blk : Fin d → ℕ) (j : ℕ) :
    Module.finrank K (chainSub T blk j) = (Finset.univ.filter fun c => blk c < j).card := by
  have hu : IsUnit T.det := Matrix.isUnit_det_of_right_inverse hT
  have hind : LinearIndependent K T.col :=
    Matrix.linearIndependent_col_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det T).2 hu)
  have hsub : LinearIndependent K (fun c : {c : Fin d // blk c < j} => fun r => T r c.1) :=
    hind.comp (fun c : {c : Fin d // blk c < j} => c.1) Subtype.val_injective
  rw [chainSub, finrank_span_eq_card hsub]
  rw [Fintype.card_subtype]

/-- the dimensions of successive quotients add up: `dim U_{j+1} = dim U_j + #(columns of block j)`. -/
theorem finrank_chainSub_succ {T Tinv : Matrix (Fin d) (Fin d) K} (hT : T * Tinv = 1) (blk : Fin d → ℕ) (j : ℕ) :
    Module.finrank K (chainSub T blk (j + 1)) =
      Module.finrank K (chainSub T blk j) + (Finset.univ.filter fun c => blk c = j).card := by
  rw [finrank_chainSub hT, finrank_chainSub hT, ← Finset.card_union_of_disjoint]
  · congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_filter]
    intro c _ h1 h2
    omega

/-- when `j` exceeds all block indices, the chain reaches the whole space. -/
theorem finrank_chainSub_top {T Tinv : Matrix (Fin d) (Fin d) K} (hT : T * Tinv = 1) (blk : Fin d → ℕ) (j : ℕ)
    (hj : ∀ c, blk c < j) : Module.finrank K (chainSub T blk j) = d := by
  rw [finrank_chainSub hT]
  simp [hj]

end SNFCert.Modular
