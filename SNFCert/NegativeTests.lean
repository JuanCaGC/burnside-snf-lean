import SNFCert.Instances

/-!
# Negative tests (task C5): the checker REJECTS corrupted certificates

A checker that never says `false` would also pass every positive test.  This file therefore proves,
by `decide +kernel`, that `Certificate.check = false` for corrupted copies of the real `S₃`
certificate (10 × 7), and, for each corruption, which conjunct of `check` is the one that fails:

| corrupted | fails | still true |
|---|---|---|
| `A` (entry (0,0) + 1) | `U A V = D` | `U Uinv = 1`, `V Vinv = 1`, `D` diagonal |
| `U` | `U A V = D` and `U Uinv = 1` | `V Vinv = 1`, `D` diagonal |
| `V` | `U A V = D` and `V Vinv = 1` | `U Uinv = 1`, `D` diagonal |
| `D` on the diagonal ((6,6): 2 ↦ 3, i.e. it would claim `ℤ/3`) | `U A V = D` | all others |
| `D` off the diagonal ((0,1)) | `U A V = D` and `IsDiagRect D` | `U Uinv = 1`, `V Vinv = 1` |
| `Uinv` | `U Uinv = 1` | `U A V = D`, `V Vinv = 1`, diagonal |
| `Vinv` | `V Vinv = 1` | `U A V = D`, `U Uinv = 1`, diagonal |
| `D` non-diagonal but *consistent* (`A' := Uinv D' Vinv`) | `IsDiagRect D'` only | the three equations |

Additional sections: forged "unimodular" `U` (no `Uinv` can exist), glue tests for `toMat` / `WF`
(silent padding/truncation, caught only by `WF`), edge-case certificates (`m = 0`, `n = 0`, `m < n`,
`m > n`, zero matrix, negative and unit diagonal entries, row/column orientation), and the fact that
`checkSmith` (divisibility chain) is strictly stronger than `check`.

The mutations are applied to the *exported list data* (`Data.S3.*`) by `bump`, which adds `1` to a single
entry and keeps the shape (`WF` is re-proved for every mutated list, so rejection is not due to
malformed data).  Mutation tests are self-validating: if `bump` did nothing, `check = false` could not
be proved, because `S3_check : S3cert.check = true`.

Nothing here is used by the main theorems; it is imported by the root only so that `lake build`
re-runs the tests.
-/

open Matrix

namespace SNFCert
namespace NegativeTests

/-! ## Helpers for the tests (not part of the trusted base) -/

/-- Replace entry `(i, j)` of a list-of-lists matrix by `v` (entries outside the list are untouched). -/
def setEntry (L : List (List ℤ)) (i j : ℕ) (v : ℤ) : List (List ℤ) :=
  L.mapIdx fun r row => if r = i then row.mapIdx fun c x => if c = j then v else x else row

/-- Add `1` to entry `(i, j)`: always changes the matrix when `(i, j)` is in range. -/
def bump (L : List (List ℤ)) (i j : ℕ) : List (List ℤ) :=
  setEntry L i j (((L.getD i []).getD j 0) + 1)

/-- Positive control for the patch function: patching with the old value is the identity, and patching
changes exactly the targeted entry. -/
example : setEntry Data.S3.A 0 0 (-1) = Data.S3.A := by decide +kernel
example : toMat 10 7 (bump Data.S3.A 0 0) 0 0 = 0 := by decide +kernel      -- was -1
example : toMat 10 7 (bump Data.S3.A 0 0) 0 1 = 1 := by decide +kernel      -- untouched
example : toMat 10 7 (bump Data.S3.A 0 0) 1 0 = 0 := by decide +kernel      -- untouched

/-- The characterisation of `check` used by the tests (the converse of `Certificate.check_spec`). -/
theorem check_eq_true_iff {m n : ℕ} (c : Certificate m n) :
    c.check = true ↔
      (c.U * c.A * c.V = c.D ∧ c.U * c.Uinv = 1 ∧ c.V * c.Vinv = 1 ∧ IsDiagRect c.D) := by
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem check_eq_false_of {m n : ℕ} (c : Certificate m n)
    (h : ¬ (c.U * c.A * c.V = c.D ∧ c.U * c.Uinv = 1 ∧ c.V * c.Vinv = 1 ∧ IsDiagRect c.D)) :
    c.check = false := by
  cases hc : c.check
  · rfl
  · exact absurd ((check_eq_true_iff c).1 hc) h

/-! ## 0. Positive control: the uncorrupted S₃ certificate is accepted -/

theorem control_S3 : S3cert.check = true := S3_check

/-! ## 1. One corrupted matrix at a time (S₃, 10 × 7) -/

/-- `A (0,0) : -1 ↦ 0`. -/
def mutA : Certificate 10 7 := { S3cert with A := toMat 10 7 (bump Data.S3.A 0 0) }
/-- `U (0,0) : -1 ↦ 0`. -/
def mutU : Certificate 10 7 := { S3cert with U := toMat 10 10 (bump Data.S3.U 0 0) }
/-- `V (0,0) : 1 ↦ 2`. -/
def mutV : Certificate 10 7 := { S3cert with V := toMat 7 7 (bump Data.S3.V 0 0) }
/-- `D (6,6) : 2 ↦ 3`: still diagonal, but it would claim the group `ℤ/3` instead of `ℤ/2`. -/
def mutDdiag : Certificate 10 7 := { S3cert with D := toMat 10 7 (bump Data.S3.D 6 6) }
/-- `D (0,1) : 0 ↦ 1`: no longer diagonal. -/
def mutDoff : Certificate 10 7 := { S3cert with D := toMat 10 7 (bump Data.S3.D 0 1) }
/-- `Uinv (0,0)`. -/
def mutUinv : Certificate 10 7 := { S3cert with Uinv := toMat 10 10 (bump Data.S3.Uinv 0 0) }
/-- `Vinv (0,0)`. -/
def mutVinv : Certificate 10 7 := { S3cert with Vinv := toMat 7 7 (bump Data.S3.Vinv 0 0) }

/-- The mutated lists keep the right shape, so the rejections below are not caused by malformed data. -/
theorem mutations_keep_shape :
    WF 10 7 (bump Data.S3.A 0 0) && WF 10 10 (bump Data.S3.U 0 0) &&
    WF 7 7 (bump Data.S3.V 0 0) && WF 10 7 (bump Data.S3.D 6 6) && WF 10 7 (bump Data.S3.D 0 1) &&
    WF 10 10 (bump Data.S3.Uinv 0 0) && WF 7 7 (bump Data.S3.Vinv 0 0) = true := by
  decide +kernel

-- The headline statements: `check = false`.
theorem mutA_rejected : mutA.check = false := by decide +kernel
theorem mutU_rejected : mutU.check = false := by decide +kernel
theorem mutV_rejected : mutV.check = false := by decide +kernel
theorem mutDdiag_rejected : mutDdiag.check = false := by decide +kernel
theorem mutDoff_rejected : mutDoff.check = false := by decide +kernel
theorem mutUinv_rejected : mutUinv.check = false := by decide +kernel
theorem mutVinv_rejected : mutVinv.check = false := by decide +kernel

-- Which conjunct fails (the failing ones are decided, the surviving ones are inherited from `S3_*`).
theorem mutA_which : ¬ (mutA.U * mutA.A * mutA.V = mutA.D) ∧
    mutA.U * mutA.Uinv = 1 ∧ mutA.V * mutA.Vinv = 1 ∧ IsDiagRect mutA.D :=
  ⟨by decide +kernel, S3_UUinv, S3_VVinv, S3_diag⟩

theorem mutU_which : ¬ (mutU.U * mutU.A * mutU.V = mutU.D) ∧ ¬ (mutU.U * mutU.Uinv = 1) ∧
    mutU.V * mutU.Vinv = 1 ∧ IsDiagRect mutU.D :=
  ⟨by decide +kernel, by decide +kernel, S3_VVinv, S3_diag⟩

theorem mutV_which : ¬ (mutV.U * mutV.A * mutV.V = mutV.D) ∧ mutV.U * mutV.Uinv = 1 ∧
    ¬ (mutV.V * mutV.Vinv = 1) ∧ IsDiagRect mutV.D :=
  ⟨by decide +kernel, S3_UUinv, by decide +kernel, S3_diag⟩

theorem mutDdiag_which : ¬ (mutDdiag.U * mutDdiag.A * mutDdiag.V = mutDdiag.D) ∧
    mutDdiag.U * mutDdiag.Uinv = 1 ∧ mutDdiag.V * mutDdiag.Vinv = 1 ∧ IsDiagRect mutDdiag.D :=
  ⟨by decide +kernel, S3_UUinv, S3_VVinv, by decide +kernel⟩

theorem mutDoff_which : ¬ (mutDoff.U * mutDoff.A * mutDoff.V = mutDoff.D) ∧
    mutDoff.U * mutDoff.Uinv = 1 ∧ mutDoff.V * mutDoff.Vinv = 1 ∧ ¬ IsDiagRect mutDoff.D :=
  ⟨by decide +kernel, S3_UUinv, S3_VVinv, by decide +kernel⟩

theorem mutUinv_which : mutUinv.U * mutUinv.A * mutUinv.V = mutUinv.D ∧
    ¬ (mutUinv.U * mutUinv.Uinv = 1) ∧ mutUinv.V * mutUinv.Vinv = 1 ∧ IsDiagRect mutUinv.D :=
  ⟨S3_UAV, by decide +kernel, S3_VVinv, S3_diag⟩

theorem mutVinv_which : mutVinv.U * mutVinv.A * mutVinv.V = mutVinv.D ∧
    mutVinv.U * mutVinv.Uinv = 1 ∧ ¬ (mutVinv.V * mutVinv.Vinv = 1) ∧ IsDiagRect mutVinv.D :=
  ⟨S3_UAV, S3_UUinv, by decide +kernel, S3_diag⟩

/-! ## 2. Only `IsDiagRect` fails

`D' = D + e₀₁` is not diagonal.  Setting `A' := Uinv * D' * Vinv` makes the three matrix equations hold
for `(A', U, V, D')` with the *real* `U, V, Uinv, Vinv`; the single reason for rejection is `IsDiagRect`. -/

/-- `D'` of the real certificate with the off-diagonal entry `(0,1)` set to `1`. -/
def Dbad : Matrix (Fin 10) (Fin 7) ℤ := toMat 10 7 (bump Data.S3.D 0 1)

def mutDiagOnly : Certificate 10 7 :=
  { S3cert with A := S3cert.Uinv * Dbad * S3cert.Vinv, D := Dbad }

theorem mutDiagOnly_which :
    mutDiagOnly.U * mutDiagOnly.A * mutDiagOnly.V = mutDiagOnly.D ∧
    mutDiagOnly.U * mutDiagOnly.Uinv = 1 ∧ mutDiagOnly.V * mutDiagOnly.Vinv = 1 ∧
    ¬ IsDiagRect mutDiagOnly.D :=
  ⟨by decide +kernel, S3_UUinv, S3_VVinv, by decide +kernel⟩

theorem mutDiagOnly_rejected : mutDiagOnly.check = false := by decide +kernel

/-- The groups are not even the same: a non-diagonal `D` must not be read as a diagonal one.  Here the
claimed `diagEntry` would be the diagonal of `Dbad`, which equals that of the true `D`. -/
example : diagEntry Dbad = diagEntry (toMat 10 7 Data.S3.D) := by decide +kernel

/-! ## 3. A forged "unimodular" `U` cannot be certified

`A = [1]` presents the trivial group.  The data `U = [2]`, `V = [1]`, `D = [2]` satisfy `U A V = D` and
`D` is diagonal, and would claim `ℤ/2`.  But `2 · x = 1` has no integer solution, so *no* `Uinv`
passes `U * Uinv = 1`. -/

theorem forged_U_has_no_inverse (Uinv : Matrix (Fin 1) (Fin 1) ℤ) :
    (toMat 1 1 [[2]]) * Uinv ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [toMat, Matrix.mul_apply] at this
  omega

theorem forged_certificate_rejected (c : Certificate 1 1)
    (hU : c.U = toMat 1 1 [[2]]) : c.check = false := by
  apply check_eq_false_of
  rintro ⟨-, h, -, -⟩
  exact forged_U_has_no_inverse c.Uinv (hU ▸ h)

/-! ## 4. Glue: `toMat` silently pads/truncates, `WF` is what catches it -/

-- ragged row: the missing entry is read as `0` ...
example : toMat 2 2 [[1], [2, 3]] 0 1 = 0 := by rfl
-- ... but `WF` says no.
example : WF 2 2 [[1], [2, 3]] = false := by decide
-- an extra row is silently ignored by `toMat` ...
example : toMat 1 1 [[1], [2]] = toMat 1 1 [[1]] := by decide +kernel
-- ... but `WF` says no.
example : WF 1 1 [[1], [2]] = false := by decide
-- too few rows: padded with zero rows
example : toMat 2 1 [[5]] 1 0 = 0 := by rfl
example : WF 2 1 [[5]] = false := by decide
-- entries are *not* transposed: row index first
example : toMat 2 3 [[1, 2, 3], [4, 5, 6]] 0 2 = 3 := by rfl
example : toMat 2 3 [[1, 2, 3], [4, 5, 6]] 1 0 = 4 := by rfl

/-! ## 5. Edge cases (vacuity: the hypotheses are satisfiable beyond the three big instances)

`mk m n A U V D Uinv Vinv` builds a certificate from lists.  For each case: `check = true`, and the
invariants `freeRank`, `torsionInvariants` read off `diagEntry D`. -/

def mk (m n : ℕ) (A U V D Ui Vi : List (List ℤ)) : Certificate m n :=
  ⟨toMat m n A, toMat m m U, toMat n n V, toMat m n D, toMat m m Ui, toMat n n Vi⟩

/-- `m = n = 0`: the trivial group. -/
def c00 : Certificate 0 0 := mk 0 0 [] [] [] [] [] []
example : c00.check = true := by decide +kernel
example : freeRank (diagEntry c00.D) = 0 ∧ torsionInvariants (diagEntry c00.D) = [] := by
  decide +kernel

/-- `m = 0 < n = 2`: no relations; `ℤ²`.  Tests the padding of `diagEntry` by `0`. -/
def c02 : Certificate 0 2 := mk 0 2 [] [] [[1, 0], [0, 1]] [] [] [[1, 0], [0, 1]]
example : c02.check = true := by decide +kernel
example : freeRank (diagEntry c02.D) = 2 ∧ torsionInvariants (diagEntry c02.D) = [] := by
  decide +kernel

/-- `n = 0 < m = 2`: two (empty) relations on no generators; trivial group. -/
def c20 : Certificate 2 0 := mk 2 0 [[], []] [[1, 0], [0, 1]] [] [[], []] [[1, 0], [0, 1]] []
example : c20.check = true := by decide +kernel
example : freeRank (diagEntry c20.D) = 0 ∧ torsionInvariants (diagEntry c20.D) = [] := by
  decide +kernel

/-- `m = 1 < n = 3`: `ℤ³ / ⟨(6,4,0)⟩ ≅ ℤ² × ℤ/2`. -/
def c13 : Certificate 1 3 :=
  mk 1 3 [[6, 4, 0]] [[1]] [[-1, 2, 0], [2, -3, 0], [0, 0, 1]] [[2, 0, 0]]
    [[1]] [[3, 2, 0], [2, 1, 0], [0, 0, 1]]
example : c13.check = true := by decide +kernel
example : freeRank (diagEntry c13.D) = 2 ∧ torsionInvariants (diagEntry c13.D) = [2] := by
  decide +kernel
-- the general theorem really applies at `m < n`:
example : Nonempty (Coker c13.A ≃+ (Fin (freeRank (diagEntry c13.D)) → ℤ) ×
    Π i : Fin (torsionInvariants (diagEntry c13.D)).length,
      ZMod ((torsionInvariants (diagEntry c13.D)).get i)) :=
  c13.sound (by decide +kernel)

/-- `m = 2 > n = 1`: `ℤ / ⟨4, 6⟩ = ℤ/2` (a row of `D` below the diagonal block is zero). -/
def c21 : Certificate 2 1 :=
  mk 2 1 [[4], [6]] [[-1, 1], [3, -2]] [[1]] [[2], [0]] [[2, 1], [3, 1]] [[1]]
example : c21.check = true := by decide +kernel
example : freeRank (diagEntry c21.D) = 0 ∧ torsionInvariants (diagEntry c21.D) = [2] := by
  decide +kernel

/-- Zero matrix `2 × 2`: `ℤ²`. -/
def cZero : Certificate 2 2 :=
  mk 2 2 [[0, 0], [0, 0]] [[1, 0], [0, 1]] [[1, 0], [0, 1]] [[0, 0], [0, 0]]
    [[1, 0], [0, 1]] [[1, 0], [0, 1]]
example : cZero.check = true := by decide +kernel
example : freeRank (diagEntry cZero.D) = 2 ∧ torsionInvariants (diagEntry cZero.D) = [] := by
  decide +kernel

/-- Signs: `A = [-3]` gives `ℤ/3` (`natAbs`), `A = [-1]` gives the trivial group (`|d| = 1` dropped). -/
def cNeg3 : Certificate 1 1 := mk 1 1 [[-3]] [[1]] [[1]] [[-3]] [[1]] [[1]]
example : cNeg3.check = true := by decide +kernel
example : freeRank (diagEntry cNeg3.D) = 0 ∧ torsionInvariants (diagEntry cNeg3.D) = [3] := by
  decide +kernel
def cNeg1 : Certificate 1 1 := mk 1 1 [[-1]] [[1]] [[1]] [[-1]] [[1]] [[1]]
example : cNeg1.check = true := by decide +kernel
example : freeRank (diagEntry cNeg1.D) = 0 ∧ torsionInvariants (diagEntry cNeg1.D) = [] := by
  decide +kernel

/-! ### Orientation: rows are relations (`Coker A = ℤⁿ/rowspan A`), no transposition

`A = [[2, 3]]` is `1 × 2`: one relation `2x + 3y = 0` on two generators, quotient `≅ ℤ` (free rank 1).
Its transpose `[[2], [3]]` is `2 × 1`: one generator, relations `2x = 0` and `3x = 0`, quotient `0`. -/

def cRow : Certificate 1 2 :=
  mk 1 2 [[2, 3]] [[1]] [[-1, 3], [1, -2]] [[1, 0]] [[1]] [[2, 3], [1, 1]]
example : cRow.check = true := by decide +kernel
example : freeRank (diagEntry cRow.D) = 1 ∧ torsionInvariants (diagEntry cRow.D) = [] := by
  decide +kernel

def cCol : Certificate 2 1 :=
  mk 2 1 [[2], [3]] [[-1, 1], [3, -2]] [[1]] [[1], [0]] [[2, 1], [3, 1]] [[1]]
example : cCol.check = true := by decide +kernel
example : freeRank (diagEntry cCol.D) = 0 ∧ torsionInvariants (diagEntry cCol.D) = [] := by
  decide +kernel

/-! ### Orientation, semantically: `rowSpan` is spanned by the ROWS of `A`

`A = [[2, 3]]`: the row `(2, 3)` is in the row span, `(1, 0)` is not (so `Coker A` is not trivial).
`A' = [[2], [3]]`: the rows are `(2)` and `(3)`, so `(1) = (3) - (2)` is in the row span. -/

example : (![2, 3] : Fin 2 → ℤ) ∈ rowSpan (toMat 1 2 [[2, 3]]) :=
  LinearMap.mem_range.2 ⟨![1], by
    ext j; fin_cases j <;> simp [toMat, Matrix.vecMul, dotProduct]⟩

example : (![1, 0] : Fin 2 → ℤ) ∉ rowSpan (toMat 1 2 [[2, 3]]) := by
  rintro ⟨x, hx⟩
  have h0 := congrFun hx 0
  simp [toMat, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] at h0
  omega

example : (![1] : Fin 1 → ℤ) ∈ rowSpan (toMat 2 1 [[2], [3]]) :=
  LinearMap.mem_range.2 ⟨![-1, 1], by
    ext j; fin_cases j; simp [toMat, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]⟩

/-! ### `check` does not need the divisibility chain, `checkSmith` does

`diag(2, 3)`: a valid presentation of `ℤ/2 × ℤ/3` (`torsionInvariants = [2, 3]`, *not* the invariant
factor list `[6]`), accepted by `check`, rejected by `checkSmith`. -/

def cNoChain : Certificate 2 2 :=
  mk 2 2 [[2, 0], [0, 3]] [[1, 0], [0, 1]] [[1, 0], [0, 1]] [[2, 0], [0, 3]]
    [[1, 0], [0, 1]] [[1, 0], [0, 1]]
example : cNoChain.check = true := by decide +kernel
example : cNoChain.checkSmith = false := by decide +kernel
example : torsionInvariants (diagEntry cNoChain.D) = [2, 3] := by decide +kernel

/-! ## Axiom audit of the tests: expected `propext, Classical.choice, Quot.sound` only. -/
#print axioms mutA_rejected
#print axioms mutU_rejected
#print axioms mutV_rejected
#print axioms mutDdiag_rejected
#print axioms mutDoff_rejected
#print axioms mutUinv_rejected
#print axioms mutVinv_rejected
#print axioms mutDiagOnly_rejected
#print axioms forged_certificate_rejected

end NegativeTests
end SNFCert
