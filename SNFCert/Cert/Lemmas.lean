import SNFCert.Sparse.Bridge

/-!
# Statements that `#snf_cert` instantiates (Task L1)

The command `#snf_cert` (`SNFCert/Cert/Cmd.lean`) never writes a proof script: it builds the *arguments* of one of the two
theorems below from the parsed file and supplies, for every hypothesis, `of_decide_eq_true (Eq.refl true)` (the term
that `decide +kernel` produces), which the kernel checks.  The type of the generated theorem is the conclusion of the
lemma with its arguments instantiated, so the matrix in the statement and the matrix that was checked are the same term
by construction.

* `sparse_group` : design (b).  The kernel runs the *sparse* checker (`SNFCert.Sparse`, Task C1).
* `dense_group`  : design (a).  The kernel multiplies Mathlib matrices built by `toMat` from dense `List (List ℤ)`
  (the checker of `SNFCert/Checker.lean`, Task C0).

Both only use the existing, unchanged soundness theorems (`SparseCertificate.sound`, `Certificate.sound`).
-/

open Matrix

namespace SNFCert
namespace Cert

open Sparse

/-- REVIEW (design (b), what `#snf_cert` proves).  For a sparse integer matrix `A` (`m × n`; the meaning is
`SparseMat.toMat`: entry `(i,j)` = sum of the values stored at column `j` of row `i`), if there are `U`, `V`, `Uinv`,
`Vinv`, `T`, `d` such that the sparse certificate passes its five checks (shapes, `U·A = T`, `T·V = diag d`,
`U·Uinv = 1`, `V·Vinv = 1`), then `ℤⁿ / rowspan(A) ≃+ ℤ^f × Π ℤ/Tᵢ`, where `f` is the number of zero
entries of the (padded) diagonal and `T` the list of its absolute values `> 1`, in order (`freeRank`,
`torsionInvariants`; both re-checked by the kernel against `d`, so a wrong `f` or `T` makes the kernel reject). -/
theorem sparse_group (m n f : ℕ) (T : List ℕ) (A U V Ui Vi Tm : SparseMat) (d : List ℤ)
    (h1 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkShape = true)
    (h2 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkUA = true)
    (h3 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkTV = true)
    (h4 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkUUinv = true)
    (h5 : (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n).checkVVinv = true)
    (hf : freeRank (diagEntry (SparseMat.toMat m n (diagS m d))) = f)
    (hT : torsionInvariants (diagEntry (SparseMat.toMat m n (diagS m d))) = T) :
    Nonempty (Coker (SparseMat.toMat m n A) ≃+
      (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) := by
  subst hf hT
  exact SparseCertificate.sound (⟨A, U, V, Ui, Vi, Tm, d⟩ : SparseCertificate m n)
    (SparseCertificate.check_of_parts h1 h2 h3 h4 h5)

/-- REVIEW (design (a), what `#snf_cert … dense` proves).  The same statement for the dense matrix `A` given as
a `List (List ℤ)` (`toMat m n A`: entry `(i,j)` is `A[i][j]`, `0` if missing), with the hypotheses of the
dense checker written out: `U·A·V = D`, `U·Uinv = 1`, `V·Vinv = 1`, `D` diagonal. -/
theorem dense_group (m n f : ℕ) (T : List ℕ) (A U V D Ui Vi : List (List ℤ))
    (h1 : toMat m m U * toMat m n A * toMat n n V = toMat m n D)
    (h2 : toMat m m U * toMat m m Ui = 1)
    (h3 : toMat n n V * toMat n n Vi = 1)
    (h4 : IsDiagRect (toMat m n D))
    (hf : freeRank (diagEntry (toMat m n D)) = f)
    (hT : torsionInvariants (diagEntry (toMat m n D)) = T) :
    Nonempty (Coker (toMat m n A) ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) := by
  subst hf hT
  refine Certificate.sound
    ({ A := toMat m n A, U := toMat m m U, V := toMat n n V, D := toMat m n D,
       Uinv := toMat m m Ui, Vinv := toMat n n Vi } : Certificate m n) ?_
  simp [Certificate.check, h1, h2, h3, h4]

end Cert
end SNFCert
