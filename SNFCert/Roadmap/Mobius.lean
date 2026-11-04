import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Pi

/-!
# Möbius inversion on finite posets, in the form used by Tschinkel–Yang–Zhang (task R4, step 4)

Paper: arXiv:2112.12801 §2 (Möbius inversion) and its use in §5 (Theorem 5.2).

## What Mathlib already has (`Mathlib/Combinatorics/Enumerative/IncidenceAlgebra.lean`)
* `IncidenceAlgebra.mu 𝕜 a b` : the Möbius function of a locally finite order, defined by
  `μ(a,a)=1`, `μ(a,b) = -∑_{a≤x<b} μ(a,x)` (this is the recursive definition of the paper, D1);
* `sum_Icc_mu_right : ∑_{x∈[a,b]} μ(a,x) = [a=b]`, `sum_Icc_mu_left : ∑_{x∈[a,b]} μ(x,b) = [a=b]`;
* `moebius_inversion_top / _bot` : inversion, but **only for posets with a top (resp. bottom)**.

## What is missing and is proved here
1. `psi`, `phi`, `phi_psi`, `psi_phi`: the paper's maps `Ψ : (H) ↦ ∑_{H'≤H} (H')` and
   `Φ : (H) ↦ ∑_{H'≤H} μ(H',H)(H')` on `ℤ[P]` (coordinates: functions `P → ℤ`) are mutually inverse
   for **any finite poset** `P` (the poset `𝓗` of abelian subgroups has no top in general, e.g. `S₃`).
2. `weisner_inf` : the dual Weisner theorem for finite lattices with top,
   `∑_{x ⊓ a = c} μ(x,⊤) = 0` for `c ≤ a < ⊤`; `lemma_2_1` is **Lemma 2.1 of the paper**
   (the lattice is the subgroup lattice of a finite group; the paper takes it abelian, but the
   statement and the proof do not use that).

Nothing here is a `REVIEW:` definition: `psi`/`phi` are only the coordinate form of the paper's `Ψ`/`Φ`
on the free module on a poset (not yet on symbols `SC_n(G)`).
-/

open Finset IncidenceAlgebra

namespace SNFCert.Roadmap

/-! ## 1. `Ψ` and `Φ` are inverse on any finite poset -/

section Inversion

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableLE P]
  [LocallyFiniteOrder P]

/-- **`Ψ`** on coordinates: the coefficient of `(H')` in `Ψ(∑ c_H (H))` is `∑_{H ≥ H'} c_H`
(because `Ψ((H)) = ∑_{H' ≤ H} (H')`, paper §2 D1). -/
def psi (c : P → ℤ) : P → ℤ := fun h' => ∑ h ∈ univ.filter (h' ≤ ·), c h

/-- **`Φ`** on coordinates: the coefficient of `(H')` in `Φ(∑ c_H (H))` is `∑_{H ≥ H'} μ(H',H) c_H`
(because `Φ((H)) = ∑_{H' ≤ H} μ(H',H) (H')`, paper §2 D1). -/
def phi (c : P → ℤ) : P → ℤ := fun h' => ∑ h ∈ univ.filter (h' ≤ ·), mu ℤ h' h * c h

omit [DecidableEq P] in
/-- Swap `∑_{x ≤ y ≤ z}` : the sum over `y ≥ x` and then `z ≥ y` is the sum over `z ≥ x` and then
`y ∈ [x, z]`. -/
theorem sum_swap_Ici (F : P → P → ℤ) (x : P) :
    ∑ y ∈ univ.filter (x ≤ ·), ∑ z ∈ univ.filter (y ≤ ·), F y z =
      ∑ z ∈ univ.filter (x ≤ ·), ∑ y ∈ Icc x z, F y z := by
  refine Finset.sum_comm' ?_
  intro y z
  simp only [mem_filter, mem_univ, true_and, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h1.trans h2⟩
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩

omit [LocallyFiniteOrder P] in
/-- `∑_{z ≥ x} [x = z] c z = c x`. -/
theorem sum_Ici_delta (c : P → ℤ) (x : P) :
    ∑ z ∈ univ.filter (x ≤ ·), (if x = z then (1 : ℤ) else 0) * c z = c x := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz; simp [Ne.symm hz]
  · intro h; simp at h

/-- **`Φ ∘ Ψ = id`** (Möbius inversion, paper §2 D1). -/
theorem phi_psi (c : P → ℤ) : phi (psi c) = c := by
  funext x
  simp only [phi, psi]
  have h : ∀ y ∈ univ.filter (x ≤ ·), mu ℤ x y * ∑ z ∈ univ.filter (y ≤ ·), c z =
      ∑ z ∈ univ.filter (y ≤ ·), mu ℤ x y * c z := fun y _ => by rw [mul_sum]
  rw [sum_congr rfl h, sum_swap_Ici (fun y z => mu ℤ x y * c z) x]
  have h2 : ∀ z ∈ univ.filter (x ≤ ·), ∑ y ∈ Icc x z, mu ℤ x y * c z =
      (if x = z then (1 : ℤ) else 0) * c z := fun z _ => by
    rw [← sum_mul, sum_Icc_mu_right]
  rw [sum_congr rfl h2, sum_Ici_delta]

/-- **`Ψ ∘ Φ = id`**. -/
theorem psi_phi (c : P → ℤ) : psi (phi c) = c := by
  funext x
  simp only [phi, psi]
  rw [sum_swap_Ici (fun y z => mu ℤ y z * c z) x]
  have h2 : ∀ z ∈ univ.filter (x ≤ ·), ∑ y ∈ Icc x z, mu ℤ y z * c z =
      (if x = z then (1 : ℤ) else 0) * c z := fun z _ => by
    rw [← sum_mul, sum_Icc_mu_left]
  rw [sum_congr rfl h2, sum_Ici_delta]

/-- `Ψ`, `Φ` as mutually inverse `ℤ`-linear automorphisms of `ℤ[P] = (P → ℤ)`. -/
def psiPhiEquiv : (P → ℤ) ≃ₗ[ℤ] (P → ℤ) where
  toFun := psi
  invFun := phi
  map_add' c d := by funext h'; simp [psi, sum_add_distrib]
  map_smul' r c := by funext h'; simp [psi, mul_sum]
  left_inv := phi_psi
  right_inv := psi_phi

end Inversion

/-! ## 2. Weisner's theorem (dual form) = Lemma 2.1 of the paper -/

section Weisner

variable {L : Type*} [Lattice L] [OrderTop L] [Fintype L] [DecidableEq L] [DecidableLE L]
  [LocallyFiniteOrder L]

/-- **Dual Weisner theorem.** In a finite lattice with top, for `c ≤ a < ⊤`:
`∑_{x ⊓ a = c} μ(x, ⊤) = 0`.  (If `c ≰ a` the sum is empty, so `c ≤ a` need not be assumed.)

Proof (written out): `[x ⊓ a = c] = ∑_{y ∈ [c, x ⊓ a]} μ(c,y) = ∑_{y ∈ [c,a], y ≤ x} μ(c,y)` and
`∑_{x ≥ y} μ(x,⊤) = [y = ⊤]`, which is `0` for `y ≤ a < ⊤`. -/
theorem weisner_inf {a c : L} (ha : a ≠ ⊤) :
    ∑ x ∈ univ.filter (fun x => x ⊓ a = c), mu ℤ x ⊤ = 0 := by
  have key : ∀ x : L, (if x ⊓ a = c then (1 : ℤ) else 0) =
      ∑ y ∈ Icc c a, if y ≤ x then mu ℤ c y else 0 := by
    intro x
    have h := sum_Icc_mu_right (𝕜 := ℤ) c (x ⊓ a)
    have hI : Icc c (x ⊓ a) = (Icc c a).filter (· ≤ x) := by
      ext y; simp only [mem_Icc, le_inf_iff, mem_filter]; tauto
    rw [← sum_filter, ← hI, h]
    by_cases hx : x ⊓ a = c
    · simp [hx]
    · simp [hx, Ne.symm hx]
  have hI : ∀ y : L, ∑ x : L, mu ℤ x ⊤ * (if y ≤ x then mu ℤ c y else 0) =
      mu ℤ c y * (if y = ⊤ then 1 else 0) := by
    intro y
    rw [← sum_Icc_mu_left (𝕜 := ℤ) y ⊤]
    have : Icc y ⊤ = univ.filter (y ≤ ·) := by ext; simp
    rw [this, mul_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp [mul_comm]
  calc ∑ x ∈ univ.filter (fun x => x ⊓ a = c), mu ℤ x ⊤
      = ∑ x : L, mu ℤ x ⊤ * (if x ⊓ a = c then (1 : ℤ) else 0) := by
        rw [sum_filter]; refine sum_congr rfl fun x _ => ?_; split_ifs <;> simp
    _ = ∑ x : L, ∑ y ∈ Icc c a, mu ℤ x ⊤ * (if y ≤ x then mu ℤ c y else 0) := by
        refine sum_congr rfl fun x _ => ?_; rw [key x, mul_sum]
    _ = ∑ y ∈ Icc c a, ∑ x : L, mu ℤ x ⊤ * (if y ≤ x then mu ℤ c y else 0) := sum_comm
    _ = ∑ y ∈ Icc c a, mu ℤ c y * (if y = ⊤ then 1 else 0) := sum_congr rfl fun y _ => hI y
    _ = 0 := by
        refine sum_eq_zero fun y hy => ?_
        have hya : y ≤ a := (mem_Icc.1 hy).2
        have : y ≠ ⊤ := fun h => ha (top_le_iff.1 (h ▸ hya))
        simp [this]

end Weisner

/-! ## 3. Lemma 2.1 for the subgroup lattice of a finite group -/

section Subgroups

variable (G : Type*) [Group G]

open scoped Classical in
/-- Subgroup lattices of finite groups are locally finite (any choice: `LocallyFiniteOrder` is a
subsingleton, so `mu` does not depend on it). -/
noncomputable abbrev subgroupLFO [Fintype (Subgroup G)] : LocallyFiniteOrder (Subgroup G) :=
  Fintype.toLocallyFiniteOrder

attribute [local instance] subgroupLFO

open scoped Classical in
/-- **Lemma 2.1 of Tschinkel–Yang–Zhang** (paper §2; there `G` is finite abelian and `μ` is the
Möbius function of the lattice of subgroups of `G`).  For `H'' ≤ H' < G`:
`∑_{H ≤ G, H ∩ H' = H''} μ(H, G) = 0`. -/
theorem lemma_2_1 [Fintype (Subgroup G)] {H' H'' : Subgroup G} (_h : H'' ≤ H')
    (hne : H' ≠ ⊤) :
    ∑ H ∈ (univ : Finset (Subgroup G)).filter (fun H => H ⊓ H' = H''), mu ℤ H ⊤ = 0 :=
  weisner_inf hne

end Subgroups

end SNFCert.Roadmap

#print axioms SNFCert.Roadmap.phi_psi
#print axioms SNFCert.Roadmap.psi_phi
#print axioms SNFCert.Roadmap.weisner_inf
#print axioms SNFCert.Roadmap.lemma_2_1
