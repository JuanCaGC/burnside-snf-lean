import Mathlib
import SNFCert.Modular.Chain
import SNFCert.Modular.NortonMat

/-!
# From irreducible diagonal blocks to maximal steps of the chain (task R8, item 1, bridge)

`NortonMat.lean` proves "the block matrices `D_k` (diagonal block of `S_k = T⁻¹ρ_kT`) have no stable subspaces except `⊥, ⊤`".
`Chain.lean` proves that for `ρ_k T = T S_k` with `S_k` block upper triangular the spans `U_j = chainSub T blk j` are `ρ_k`-stable.
This file connects the two: **the step `U_j ⊂ U_{j+1}` is maximal**, i.e. every `ρ`-stable `W` with `U_j ≤ W ≤ U_{j+1}` is `U_j` or
`U_{j+1}` -- which is what "the `j`-th composition factor `U_{j+1}/U_j` is irreducible" means for a chain of submodules.
-/

open Matrix

namespace SNFCert.Modular

variable {K : Type*} [Field K] {d s : ℕ}

theorem mem_chainSub_iff (T : Matrix (Fin d) (Fin d) K) (blk : Fin d → ℕ) (j : ℕ) (x : Fin d → K) :
    x ∈ chainSub T blk j ↔ ∃ y : Fin d → K, (∀ c, j ≤ blk c → y c = 0) ∧ T *ᵥ y = x := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨c, hc⟩, rfl⟩ := hx
      refine ⟨Pi.single c 1, fun c' hc' => ?_, ?_⟩
      · have : c' ≠ c := fun h => by subst h; omega
        simp [this]
      · ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, fun c hc => by simp [ha c hc, hb c hc], by rw [Matrix.mulVec_add]⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨a • b, fun c hc => by simp [hb c hc], by rw [Matrix.mulVec_smul]⟩
  · rintro ⟨y, hy, rfl⟩
    have : T *ᵥ y = ∑ c : Fin d, y c • (fun r => T r c) := by
      ext r; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [this]
    refine Submodule.sum_mem _ fun c _ => ?_
    by_cases hc : blk c < j
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩)
    · simp [hy c (not_lt.1 hc)]

/-- extension by zero along `e : Fin s → Fin d`. -/
noncomputable def embedL (e : Fin s → Fin d) : (Fin s → K) →ₗ[K] (Fin d → K) where
  toFun z c := if h : ∃ a, e a = c then z h.choose else 0
  map_add' z w := by ext c; by_cases h : ∃ a, e a = c <;> simp [h]
  map_smul' a z := by ext c; by_cases h : ∃ a', e a' = c <;> simp [h]

theorem embedL_apply {e : Fin s → Fin d} (he : Function.Injective e) (z : Fin s → K) (a : Fin s) :
    embedL e z (e a) = z a := by
  have h : ∃ a', e a' = e a := ⟨a, rfl⟩
  simp only [embedL, LinearMap.coe_mk, AddHom.coe_mk, h, dite_true]
  exact congrArg z (he h.choose_spec)

theorem embedL_of_not {e : Fin s → Fin d} (z : Fin s → K) (c : Fin d) (h : ¬∃ a, e a = c) :
    embedL e z c = 0 := by
  simp [embedL, h]

theorem sum_reindex {e : Fin s → Fin d} (he : Function.Injective e) (g : Fin d → K)
    (hg : ∀ c, ¬(∃ a, e a = c) → g c = 0) : ∑ c, g c = ∑ b, g (e b) := by
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (g := e) (fun x _ y _ h => he h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  apply hg c
  simpa using hc

/-- **The step `U_j ⊂ U_{j+1}` of a chain is maximal when the `j`-th diagonal block is irreducible.**
REVIEW: `ps` = list of pairs `(ρ, S)` with `ρ * T = T * S` (`ρ` = generator acting on `K^d` by `x ↦ ρ *ᵥ x`, `S` = its matrix in the adapted
basis `T`), `S r c = 0` when `blk c < blk r` (block upper triangular), `e : Fin s → Fin d` enumerates the columns of block `j`
(`blk c = j ↔ c ∈ range e`), `Ds` lists diagonal blocks `S|_{block j}` of pairs (each member of `Ds` is one), and `hirr` says no subspace of `K^s` other than
`⊥, ⊤` is stable under `Ds`.  Conclusion: every `ρ`-stable `W` between `chainSub T blk j` and `chainSub T blk (j+1)` equals one of them. -/
theorem chain_step_maximal (ps : List (Matrix (Fin d) (Fin d) K × Matrix (Fin d) (Fin d) K))
    (T : Matrix (Fin d) (Fin d) K) (blk : Fin d → ℕ)
    (h : ∀ q ∈ ps, q.1 * T = T * q.2) (hS : ∀ q ∈ ps, ∀ r c, blk c < blk r → q.2 r c = 0)
    (j : ℕ) (e : Fin s → Fin d) (he : Function.Injective e) (hrange : ∀ c, blk c = j ↔ ∃ a, e a = c)
    (Ds : List (Matrix (Fin s) (Fin s) K)) (hD : ∀ M ∈ Ds, ∃ q ∈ ps, M = Matrix.of fun a b => q.2 (e a) (e b))
    (hirr : ∀ V : Submodule K (Fin s → K), (∀ M ∈ Ds, ∀ y ∈ V, M *ᵥ y ∈ V) → V = ⊥ ∨ V = ⊤)
    (W : Submodule K (Fin d → K)) (hW : ∀ q ∈ ps, ∀ x ∈ W, q.1 *ᵥ x ∈ W)
    (hlo : chainSub T blk j ≤ W) (hhi : W ≤ chainSub T blk (j + 1)) :
    W = chainSub T blk j ∨ W = chainSub T blk (j + 1) := by
  -- the key identity  S (embed z) = embed (D z) + u  with  u ∈ (zero on blocks ≥ j)
  have key : ∀ q ∈ ps, ∀ z : Fin s → K, ∃ u : Fin d → K, (∀ r, j ≤ blk r → u r = 0) ∧
      q.2 *ᵥ embedL e z = embedL e ((Matrix.of fun a b => q.2 (e a) (e b)) *ᵥ z) + u := by
    intro q hq z
    refine ⟨q.2 *ᵥ embedL e z - embedL e ((Matrix.of fun a b => q.2 (e a) (e b)) *ᵥ z), ?_, by abel⟩
    intro r hr
    by_cases hrj : blk r = j
    · obtain ⟨a, rfl⟩ := (hrange r).1 hrj
      rw [Pi.sub_apply, embedL_apply he]
      have : (q.2 *ᵥ embedL e z) (e a) = ∑ b, q.2 (e a) (e b) * z b := by
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_reindex he]
        · simp [embedL_apply he]
        · intro c hc; simp [embedL_of_not z c hc]
      rw [this]
      simp [Matrix.mulVec, dotProduct]
    · have hrj' : j < blk r := by omega
      have hr0 : ¬∃ a, e a = r := fun hh => hrj ((hrange r).2 hh)
      rw [Pi.sub_apply, embedL_of_not _ r hr0, sub_zero]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : ∃ a, e a = c
      · have : blk c = j := (hrange c).2 hc
        rw [hS q hq r c (by omega), zero_mul]
      · rw [embedL_of_not z c hc, mul_zero]
  -- the subspace `W̃ ⊆ K^s`
  let Wt : Submodule K (Fin s → K) := W.comap ((T.mulVecLin).comp (embedL e))
  have hmemWt : ∀ z, z ∈ Wt ↔ T *ᵥ embedL e z ∈ W := fun z => Iff.rfl
  have hstab : ∀ M ∈ Ds, ∀ y ∈ Wt, M *ᵥ y ∈ Wt := by
    intro M hM y hy
    obtain ⟨q, hq, rfl⟩ := hD M hM
    obtain ⟨u, hu, hq2⟩ := key q hq y
    have h1 : q.1 *ᵥ (T *ᵥ embedL e y) ∈ W := hW q hq _ ((hmemWt y).1 hy)
    have h2 : q.1 *ᵥ (T *ᵥ embedL e y) = T *ᵥ (q.2 *ᵥ embedL e y) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h q hq]
    rw [h2, hq2, Matrix.mulVec_add] at h1
    have h3 : T *ᵥ u ∈ chainSub T blk j := (mem_chainSub_iff T blk j _).2 ⟨u, hu, rfl⟩
    rw [hmemWt]
    have := W.sub_mem h1 (hlo h3)
    simpa using this
  -- decomposition of the elements of `U_{j+1}`
  have decomp : ∀ w ∈ chainSub T blk (j + 1), ∃ z : Fin s → K, ∃ w1 ∈ chainSub T blk j, w = w1 + T *ᵥ embedL e z := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := (mem_chainSub_iff T blk (j + 1) w).1 hw
    refine ⟨fun a => y (e a), T *ᵥ (y - embedL e fun a => y (e a)), ?_, by rw [← Matrix.mulVec_add]; simp⟩
    refine (mem_chainSub_iff T blk j _).2 ⟨y - embedL e fun a => y (e a), fun c hc => ?_, rfl⟩
    rw [Pi.sub_apply]
    by_cases hcr : ∃ a, e a = c
    · obtain ⟨a, rfl⟩ := hcr
      rw [embedL_apply he]; simp
    · rw [embedL_of_not _ c hcr, sub_zero]
      have : blk c ≠ j := fun hh => hcr ((hrange c).1 hh)
      exact hy c (by omega)
  rcases hirr Wt hstab with h0 | h1
  · left
    apply le_antisymm _ hlo
    intro w hw
    obtain ⟨z, w1, hw1, rfl⟩ := decomp w (hhi hw)
    have hz : z ∈ Wt := by
      rw [hmemWt]
      have := W.sub_mem hw (hlo hw1)
      simpa using this
    rw [h0, Submodule.mem_bot] at hz
    subst hz
    simpa using hw1
  · right
    apply le_antisymm hhi
    intro w hw
    obtain ⟨z, w1, hw1, rfl⟩ := decomp w hw
    have hz : z ∈ Wt := by rw [h1]; trivial
    rw [hmemWt] at hz
    exact W.add_mem (hlo hw1) hz

end SNFCert.Modular
