import SNFCert.Sparse.Soundness

/-!
# From a sparse certificate to the dense `Certificate` (Task R1)

The legacy instances (`SNFCert/Instances.lean`, `SNFCert/InstancesC2S3.lean`) state their results about the
*dense* lists `Data.S3.A`, … and used to prove `Certificate.check = true` by multiplying dense Mathlib
matrices in the kernel (158 s / 251 s, 11–12 GB).  Here is the cheap replacement:

* `SparseMat.toDense m n X` : the dense `m × n` list-of-lists of the sparse matrix `X`.
* `toMat_toDense`           : `toMat m n (toDense m n X) = SparseMat.toMat m n X` (no hypothesis on `X`).
* `check_of_dense`          : if a sparse certificate `c` passes `check` and its dense views are the lists `A U V D Uinv Vinv`,
                              then the dense `Certificate` built from `toMat` of these lists passes `Certificate.check`.

So the only kernel work left for the dense statements is the equality "dense view of the sparse data = the dense data"
(structural list equality), plus the sparse check itself.  Nothing is trusted that was not trusted before:
`Certificate.check` and `Certificate.sound` are untouched.
-/

open Matrix

namespace SNFCert
namespace Sparse

/-- Dense view of a sparse matrix: entry `(i, j)` is the sum of the values stored at column `j` of row `i`. -/
def SparseMat.toDense (m n : ℕ) (X : SparseMat) : List (List ℤ) :=
  (List.range m).map fun i => (List.range n).map fun j => (X.getD i []).val j

/-- The dense `toMat` of the dense view is the sparse `toMat` (for every `X`). -/
theorem toMat_toDense (m n : ℕ) (X : SparseMat) :
    SNFCert.toMat m n (SparseMat.toDense m n X) = SparseMat.toMat m n X := by
  ext i j
  have hi : i.val < (List.range m).length := by simpa using i.isLt
  have hj : j.val < (List.range n).length := by simpa using j.isLt
  simp [SNFCert.toMat, SparseMat.toMat, SparseMat.toDense, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range i.isLt, List.getElem?_range j.isLt]

/-- **Bridge**: a passing sparse certificate whose dense views are the given lists yields a passing dense certificate. -/
theorem check_of_dense {m n : ℕ} (c : SparseCertificate m n) (hc : c.check = true)
    (A U V D Ui Vi : List (List ℤ))
    (hA : SparseMat.toDense m n c.A = A) (hU : SparseMat.toDense m m c.U = U)
    (hV : SparseMat.toDense n n c.V = V) (hD : SparseMat.toDense m n c.D = D)
    (hUi : SparseMat.toDense m m c.Uinv = Ui) (hVi : SparseMat.toDense n n c.Vinv = Vi) :
    ({ A := SNFCert.toMat m n A, U := SNFCert.toMat m m U, V := SNFCert.toMat n n V,
       D := SNFCert.toMat m n D, Uinv := SNFCert.toMat m m Ui, Vinv := SNFCert.toMat n n Vi } :
      Certificate m n).check = true := by
  subst hA hU hV hD hUi hVi
  have := SparseCertificate.check_toCertificate hc
  simpa only [SparseCertificate.toCertificate, toMat_toDense] using this

end Sparse

/-- The four conjuncts of `Certificate.check`, extracted (so the legacy statements `S3_UAV`, … follow from `S3_check`). -/
theorem Certificate.check_parts {m n : ℕ} {c : Certificate m n} (h : c.check = true) :
    c.U * c.A * c.V = c.D ∧ c.U * c.Uinv = 1 ∧ c.V * c.Vinv = 1 ∧ IsDiagRect c.D := by
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

end SNFCert
