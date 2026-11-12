import SNFCert.Cert.Cmd
import SNFCert.Data.Sparse.S3

/-!
# Demo 2 — `target` and `strict`

Run from the project root:  `lake env lean demo/Demo2_target.lean`

* Without `target`, `#snf_cert "file"` proves a statement about the matrix READ FROM THE FILE: a producer that swaps in a
  coherent certificate of ANOTHER matrix would get a true theorem about that other matrix.
* With `target <term>` the statement is about YOUR matrix; the kernel must prove "file's matrix = target" entry by entry.
  Positive: S₃'s matrix.  Negative: a perfectly VALID certificate of another 2×3 matrix is rejected (the message names the
  first differing entry).
* `strict` additionally makes the kernel check that the diagonal of `D` is a Smith diagonal (d₀ ∣ d₁ ∣ …, all ≥ 0), so the
  reported torsion invariants form a divisibility chain (uniqueness is not proved): diag(2,3) is rejected by `strict`.
-/

open SNFCert SNFCert.Sparse

/-! ## 1. `target`: positive -/
#snf_cert "SNFCert/Cert/testdata/s3.txt" target (SparseMat.toMat 10 7 Data.Sparse.S3.A) as S3_t
#print axioms S3_t

/-! ## 2. `target`: a valid certificate of ANOTHER matrix is rejected (error on purpose) -/
def Rm : Matrix (Fin 2) (Fin 3) ℤ := !![2, -6, -2; 0, 6, 0]
#snf_cert "SNFCert/Cert/testdata/target_rect_other.txt" target Rm as N_other

/-! ## 3. `strict` -/
-- default mode: diag(2,3) is a valid diagonalisation (not the canonical invariant factors)
#snf_cert "SNFCert/Cert/testdata/target_diag23.txt" as D23
-- strict mode rejects it (error on purpose) …
#snf_cert "SNFCert/Cert/testdata/target_diag23.txt" strict as D23s
-- … and accepts diag(2,4); the statement then carries the divisibility chain
#snf_cert "SNFCert/Cert/testdata/target_diag24.txt" strict as D24s
#print axioms D24s
