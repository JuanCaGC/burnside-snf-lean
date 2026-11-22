import SNFCert.BC.Tests
import SNFCert.BC.GroupsS4C2S3

/-!
# Task C8 audit: re-enumerations of the groups (attack (a): independence of the order of `GroupEnum.els`)

`reorderEnum E σ h` is the enumeration whose `i`-th element is `E.els[σ i]`.  The `Perm` hypothesis is
proved by `decide +kernel` for each concrete `σ`; the result is a legitimate `GroupEnum` (complete,
duplicate-free), so everything proved or computed for `GroupEnum`s applies.  Nothing in the model is
changed; this file only *instantiates* it on other orderings.  The command-line driver is
`SNFCert/BC/AuditC8Main.lean`.
-/

namespace SNFCert.BC

open Equiv

/-- Re-enumeration of a `GroupEnum`: `σ` lists the old indices in the new order. -/
def reorderEnum {G : Type} [Group G] [DecidableEq G] (E : GroupEnum G) (σ : List ℕ)
    (h : (σ.map fun i => E.els.getD i 1).Perm E.els) : GroupEnum G :=
  ⟨_, h.nodup_iff.mpr E.nodup, fun g => h.mem_iff.mpr (E.complete g)⟩

/-- Same permutation applied to a label list. -/
def reorderLabels (labels : List (List ℕ)) (σ : List ℕ) : List (List ℕ) := σ.map (labels.getD · [])

/-- indices `(a*i + b) mod m` (a bijection when `gcd a m = 1`) -/
def affine (m a b : ℕ) : List ℕ := (List.range m).map fun i => (a * i + b) % m

def σS3a : List ℕ := (List.range 6).reverse
def σS3b : List ℕ := [3, 0, 5, 1, 4, 2]
def σC2S3a : List ℕ := (List.range 12).reverse
def σC2S3b : List ℕ := [7, 2, 11, 0, 5, 9, 1, 10, 3, 6, 8, 4]
def σS4a : List ℕ := (List.range 24).reverse
def σS4b : List ℕ := affine 24 5 3
def σC4a : List ℕ := [2, 0, 3, 1]
def σD5a : List ℕ := affine 10 3 4

theorem σS3a_perm : ((σS3a.map fun i => s3E.els.getD i 1)).Perm s3E.els := by decide +kernel
theorem σS3b_perm : ((σS3b.map fun i => s3E.els.getD i 1)).Perm s3E.els := by decide +kernel
theorem σC2S3a_perm : ((σC2S3a.map fun i => c2s3E.els.getD i 1)).Perm c2s3E.els := by decide +kernel
theorem σC2S3b_perm : ((σC2S3b.map fun i => c2s3E.els.getD i 1)).Perm c2s3E.els := by decide +kernel
theorem σS4a_perm : ((σS4a.map fun i => s4E.els.getD i 1)).Perm s4E.els := by decide +kernel
theorem σS4b_perm : ((σS4b.map fun i => s4E.els.getD i 1)).Perm s4E.els := by decide +kernel
theorem σC4a_perm : ((σC4a.map fun i => c4E.els.getD i 1)).Perm c4E.els := by decide +kernel
theorem σD5a_perm : ((σD5a.map fun i => d5E.els.getD i 1)).Perm d5E.els := by decide +kernel

def s3Ea := reorderEnum s3E σS3a σS3a_perm
def s3Eb := reorderEnum s3E σS3b σS3b_perm
def c2s3Ea := reorderEnum c2s3E σC2S3a σC2S3a_perm
def c2s3Eb := reorderEnum c2s3E σC2S3b σC2S3b_perm
def s4Ea := reorderEnum s4E σS4a σS4a_perm
def s4Eb := reorderEnum s4E σS4b σS4b_perm
def c4Ea := reorderEnum c4E σC4a σC4a_perm
def d5Ea := reorderEnum d5E σD5a σD5a_perm

/-! ## Extra groups with non-cyclic abelian subgroups (where the `Θ₂` term is not redundant)

`C₃ × C₃` and `C₂ × C₄` as Mathlib groups `Multiplicative (ZMod a × ZMod b)`.  Labels (images in `S₆`, 1-based) are
the permutations `(x, y) ↦ (x + a, y + b)` on two disjoint blocks; they are used only to print symbols. -/

def c3c3els : List (Multiplicative (ZMod 3 × ZMod 3)) :=
  (List.range 3).flatMap fun a => (List.range 3).map fun b => Multiplicative.ofAdd ((a : ZMod 3), (b : ZMod 3))
theorem c3c3els_complete : ∀ g : Multiplicative (ZMod 3 × ZMod 3), g ∈ c3c3els := by decide +kernel
theorem c3c3els_nodup : c3c3els.Nodup := by decide +kernel
def c3c3E : GroupEnum (Multiplicative (ZMod 3 × ZMod 3)) := ⟨c3c3els, c3c3els_nodup, c3c3els_complete⟩
def c3c3Labels : List (List ℕ) :=
  (List.range 3).flatMap fun a => (List.range 3).map fun b =>
    (List.range 3).map (fun i => (i + a) % 3 + 1) ++ (List.range 3).map (fun j => 3 + (j + b) % 3 + 1)

def c2c4els : List (Multiplicative (ZMod 2 × ZMod 4)) :=
  (List.range 2).flatMap fun a => (List.range 4).map fun b => Multiplicative.ofAdd ((a : ZMod 2), (b : ZMod 4))
theorem c2c4els_complete : ∀ g : Multiplicative (ZMod 2 × ZMod 4), g ∈ c2c4els := by decide +kernel
theorem c2c4els_nodup : c2c4els.Nodup := by decide +kernel
def c2c4E : GroupEnum (Multiplicative (ZMod 2 × ZMod 4)) := ⟨c2c4els, c2c4els_nodup, c2c4els_complete⟩
def c2c4Labels : List (List ℕ) :=
  (List.range 2).flatMap fun a => (List.range 4).map fun b =>
    (List.range 2).map (fun i => (i + a) % 2 + 1) ++ (List.range 4).map (fun j => 2 + (j + b) % 4 + 1)

/-! ### Kernel tests for the two groups where `Θ₂` is not redundant (C8 finding F1, OQ-A4)

These are *tests of the executable model*, not new statements about `BC_n(G)`: they check, by `decide +kernel`, that the
tables are groups, that `chars` has the right count on every abelian subgroup, the number of symbols at `n = 2`
(`C₃×C₃`: 64, `C₂×C₄`: 68), that the two descriptions of the `Θ₂` side condition agree on every symbol and pair
(`thetaEquivOK`), and that no row mentions a column outside the symbol list.  They do **not** check the sign of `Θ₂`
(that needs an independent oracle for these groups; see `docs/reports/audit_2026_11_22.md`). -/
theorem c3c3_group : isGroupTable c3c3E.tab = true := by decide +kernel
theorem c3c3_chars : charsCountOK c3c3E.tab = true := by decide +kernel
theorem c3c3_symbols2 : (c3c3E.tab.symbols 2).length = 64 := by decide +kernel
theorem c3c3_theta2 : thetaEquivOK c3c3E.tab 2 = true := by decide +kernel
theorem c3c3_inRange2 : rowsInRangeOK c3c3E.tab 2 = true := by decide +kernel
theorem c2c4_group : isGroupTable c2c4E.tab = true := by decide +kernel
theorem c2c4_chars : charsCountOK c2c4E.tab = true := by decide +kernel
theorem c2c4_symbols2 : (c2c4E.tab.symbols 2).length = 68 := by decide +kernel
theorem c2c4_theta2 : thetaEquivOK c2c4E.tab 2 = true := by decide +kernel
theorem c2c4_inRange2 : rowsInRangeOK c2c4E.tab 2 = true := by decide +kernel

end SNFCert.BC
