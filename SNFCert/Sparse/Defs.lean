import SNFCert.Checker

/-!
# Sparse integer matrices as row lists (Task C1): definitions

A sparse matrix is a `List` of rows; a row is a `List (ℕ × ℤ)` of `(column, value)` pairs.
Everything is plain structural recursion on `List`/`ℕ` (no well-founded recursion, no `Array`,
no `partial`), so that `decide +kernel` can evaluate it quickly.

* `SparseMat.toMat m n X` is the *meaning* of the data: entry `(i, j)` is the **sum of the values
  stored at column `j` of row `i`** (spec: `SparseMat.toMat_apply`).  This is the trusted glue.
* `SparseMat.WF m n X` (a `Bool`) says: exactly `m` rows; in every row the columns are strictly
  increasing, `< n`, and the values are nonzero.  Only `m`-many rows and the column range `< n` are
  needed for soundness; strict order + non-zero make the stored value *the* entry
  (`SparseMat.toMat_apply_of_mem`) and make equal matrices have equal lists, which is why the checker
  can compare products by structural list equality.
* `mulS X Y` multiplies by merging scaled rows of `Y` (`addRow` is a sorted merge, with a fuel
  argument so that it is structural; if the fuel ever ran out the result would be `r ++ s`, which still
  has the correct meaning — the fuel `r.length + s.length` never runs out).
-/

open Matrix

namespace SNFCert
namespace Sparse

/-- A sparse row: `(column, value)` pairs. -/
abbrev SRow := List (ℕ × ℤ)

/-- A sparse matrix: a list of sparse rows. -/
abbrev SparseMat := List SRow

/-! ## Meaning -/

/-- Value of a sparse row at column `j`: the sum of all values stored at column `j`. -/
def SRow.val (r : SRow) (j : ℕ) : ℤ := (r.map fun p => if p.1 = j then p.2 else 0).sum

/-- REVIEW: the meaning of sparse data.  Entry `(i, j)` of `toMat m n X` is the sum of the values stored
at column `j` of row `i` of `X` (`X.getD i []` is row `i`, empty if `i` is out of range).  This is exactly
what `toMat_apply` below says; for well-formed data (`WF`) at most one pair has column `j`, so the entry
is that pair's value, or `0` if there is none (`toMat_apply_of_mem`, `toMat_apply_of_not_mem`). -/
def SparseMat.toMat (m n : ℕ) (X : SparseMat) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => (X.getD i.val []).val j.val

/-- **Spec of `toMat`**: entry `(i,j)` is the sum of the values stored at column `j` of row `i`. -/
theorem SparseMat.toMat_apply (m n : ℕ) (X : SparseMat) (i : Fin m) (j : Fin n) :
    SparseMat.toMat m n X i j = ((X.getD i.val []).map fun p => if p.1 = j.val then p.2 else 0).sum :=
  rfl

/-! ## Well-formedness (a `Bool`, so the kernel can evaluate it) -/

/-- Row check: columns `≥ lo`, strictly increasing, `< n`, values nonzero. -/
def SRow.wf (n : ℕ) : ℕ → SRow → Bool
  | _, [] => true
  | lo, (j, v) :: r => decide (lo ≤ j) && decide (j < n) && decide (v ≠ 0) && SRow.wf n (j + 1) r

/-- `X` has exactly `m` rows and every row is well-formed for `n` columns. -/
def SparseMat.WF (m n : ℕ) (X : SparseMat) : Bool :=
  X.length == m && X.all (SRow.wf n 0)

/-! ## Arithmetic -/

/-- Sorted merge of two rows, adding values at equal columns and dropping zero sums.  Structural on the
fuel.  With fuel `≥ r.length + s.length` it never runs out. -/
def addRowF : ℕ → SRow → SRow → SRow
  | 0, r, s => r ++ s
  | _ + 1, [], s => s
  | _ + 1, (a, x) :: r, [] => (a, x) :: r
  | f + 1, (a, x) :: r, (b, y) :: s =>
      if a < b then (a, x) :: addRowF f r ((b, y) :: s)
      else if b < a then (b, y) :: addRowF f ((a, x) :: r) s
      else if x + y = 0 then addRowF f r s
      else (a, x + y) :: addRowF f r s

/-- Sum of two sparse rows. -/
def addRow (r s : SRow) : SRow := addRowF (r.length + s.length) r s

/-- Scalar multiple of a sparse row. -/
def smulRow (x : ℤ) (r : SRow) : SRow := r.map fun p => (p.1, x * p.2)

/-- `r · Y`: the combination `∑ x • (row l of Y)` over the pairs `(l, x)` of `r`. -/
def vecMulS (Y : SparseMat) : SRow → SRow
  | [] => []
  | (l, x) :: r => addRow (smulRow x (Y.getD l [])) (vecMulS Y r)

/-- Sparse matrix product (row by row). -/
def mulS (X Y : SparseMat) : SparseMat := X.map (vecMulS Y)

/-- The `m × m` identity as a sparse matrix. -/
def idS (m : ℕ) : SparseMat := (List.range m).map fun i => [(i, 1)]

/-- The `m × n` diagonal matrix with diagonal `d` (entries beyond `d` are `0`), as a sparse matrix. -/
def diagS (m : ℕ) (d : List ℤ) : SparseMat :=
  (List.range m).map fun i => if d.getD i 0 = 0 then [] else [(i, d.getD i 0)]

end Sparse
end SNFCert
