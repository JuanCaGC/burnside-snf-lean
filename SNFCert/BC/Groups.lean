import SNFCert.BC.Group

/-!
# Concrete groups for the model (task C2)

Each group is a Mathlib group together with a `GroupEnum` (complete, duplicate-free list; both proved
by `decide +kernel`) and a `label` (1-based image list of a permutation representation), the latter
used **only** to print symbols in the oracle format.
-/

namespace SNFCert.BC

open Equiv

/-- 1-based image list of a permutation of `Fin k`. -/
def permLabel {k : ℕ} (σ : Perm (Fin k)) : List ℕ := List.ofFn fun i => (σ i).val + 1

/-! ## S₃ = `Equiv.Perm (Fin 3)` -/

/-- The six elements of `S₃`, in lexicographic order of their image lists. -/
def s3els : List (Perm (Fin 3)) :=
  [1, swap 1 2, swap 0 1, finRotate 3, (finRotate 3)⁻¹, swap 0 2]

theorem s3els_complete : ∀ g : Perm (Fin 3), g ∈ s3els := by decide +kernel
theorem s3els_nodup : s3els.Nodup := by decide +kernel

/-- Enumeration of `Equiv.Perm (Fin 3)`. -/
def s3E : GroupEnum (Perm (Fin 3)) := ⟨s3els, s3els_nodup, s3els_complete⟩

def s3Labels : List (List ℕ) := s3els.map permLabel

/-! ## C₃ = `Multiplicative (ZMod 3)` -/

def c3els : List (Multiplicative (ZMod 3)) := [1, .ofAdd 1, .ofAdd 2]

theorem c3els_complete : ∀ g : Multiplicative (ZMod 3), g ∈ c3els := by decide +kernel
theorem c3els_nodup : c3els.Nodup := by decide +kernel

def c3E : GroupEnum (Multiplicative (ZMod 3)) := ⟨c3els, c3els_nodup, c3els_complete⟩

/-- `g^k ↦ (i ↦ i + k)`, the regular representation matching `cyclic_group(PermGroup, 3)`. -/
def c3Labels : List (List ℕ) := (List.range 3).map fun k => (List.range 3).map fun i => (i + k) % 3 + 1

/-! ## C₄ = `Multiplicative (ZMod 4)` and D₅ = `DihedralGroup 5` (relation tests only: no oracle files) -/

def c4els : List (Multiplicative (ZMod 4)) := [1, .ofAdd 1, .ofAdd 2, .ofAdd 3]
theorem c4els_complete : ∀ g : Multiplicative (ZMod 4), g ∈ c4els := by decide +kernel
theorem c4els_nodup : c4els.Nodup := by decide +kernel
def c4E : GroupEnum (Multiplicative (ZMod 4)) := ⟨c4els, c4els_nodup, c4els_complete⟩

def d5els : List (DihedralGroup 5) :=
  [.r 0, .r 1, .r 2, .r 3, .r 4, .sr 0, .sr 1, .sr 2, .sr 3, .sr 4]
theorem d5els_complete : ∀ g : DihedralGroup 5, g ∈ d5els := by decide +kernel
theorem d5els_nodup : d5els.Nodup := by decide +kernel
def d5E : GroupEnum (DihedralGroup 5) := ⟨d5els, d5els_nodup, d5els_complete⟩

end SNFCert.BC
