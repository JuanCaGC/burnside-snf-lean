import SNFCert.Roadmap.PresentedIso
import SNFCert.Roadmap.PsiS3Data
import SNFCert.BC.BC2S3
import SNFCert.Sparse.Soundness
import SNFCert.Data.Sparse.S3

/-!
# `Ψ` for `S₃`, `n = 2`: an explicit isomorphism between Julia's Theorem 5.2 group and `BCModel 2 s3E`
(task R4, step 5)

* `A1 := toMat 26 11 Data.BCModelS3.A` is the relation matrix of the model `BCModel 2 s3E`
  (`SNFCert.BC.S3bc_A`: it *is* `relMatrix 26 11 S3rows`, `S3_rows_dense`).
* `A2 := SparseMat.toMat 10 7 Data.Sparse.S3.A` is Julia's Theorem 5.2 matrix (`B₂([H,Y])` for the two
  conjugacy classes `[C₂,C₂]` and `[C₃,C₃]`).
* `Q : 11 × 7` is the map induced by the paper's `Ψ` followed by "send a symbol to the column of the
  representative of its `G`-conjugacy class of pairs `(H,Y)`" (Lemma 5.1, with `n - r` zeros implicit).
  For `S₃` every abelian subgroup has prime order, so `Ψ` is the *identity* on the 11 symbols
  (`H' ≤ H`, `H' ≠ 1` forces `H' = H`) and `Θ₂ = 0` (`H̄ = ker(b₁-b₂) = 1`).
* `R : 7 × 11` picks one symbol per column (`Φ` composed with the inclusion of representatives).

The kernel checks the four equations of `cokerEquivOfCert` (matrix data produced by the **untrusted**
`scripts/r4_psi_s3.py`).  **What this proves:** an explicit isomorphism
`Coker A2 ≃+ BCModel 2 s3E` whose underlying map on generators is `Q`.
**What it does not prove:** that `Q` equals `Ψ` followed by the Lemma 5.1 identification in general
(that identification of the *columns* of `A2` with symbols is read from the structure of the two
matrices, not proved), nor anything for other `G`, `n`.  (Lemma 5.1 itself is proved in the abstract since 22 Nov 2026, in
`Lemma51*.lean`; what is still not proved is the identification of Julia's block matrix with its quotients `B_n(H)/(C_{(H,Y)})`.)
-/

open Matrix SNFCert SNFCert.Sparse

namespace SNFCert.Roadmap

namespace PsiS3

abbrev A1 : Matrix (Fin 26) (Fin 11) ℤ := toMat 26 11 Data.BCModelS3.A
abbrev A2 : Matrix (Fin 10) (Fin 7) ℤ := SparseMat.toMat 10 7 Data.Sparse.S3.A
abbrev Q : Matrix (Fin 11) (Fin 7) ℤ := toMat 11 7 PsiS3Data.Q
abbrev R : Matrix (Fin 7) (Fin 11) ℤ := toMat 7 11 PsiS3Data.R
abbrev P1 : Matrix (Fin 26) (Fin 10) ℤ := toMat 26 10 PsiS3Data.P1
abbrev P2 : Matrix (Fin 10) (Fin 26) ℤ := toMat 10 26 PsiS3Data.P2
abbrev M : Matrix (Fin 7) (Fin 10) ℤ := toMat 7 10 PsiS3Data.M
abbrev N : Matrix (Fin 11) (Fin 26) ℤ := toMat 11 26 PsiS3Data.N

theorem eq1 : A1 * Q = P1 * A2 := by decide +kernel
theorem eq2 : A2 * R = P2 * A1 := by decide +kernel
theorem eq3 : R * Q = 1 + M * A2 := by decide +kernel
theorem eq4 : Q * R = 1 + N * A1 := by decide +kernel

/-- The explicit isomorphism `ℤ¹¹/rowspan A1 ≃ ℤ⁷/rowspan A2` (inverse direction: `Q`, `R` swapped). -/
def equiv : Coker A1 ≃+ Coker A2 := cokerEquivOfCert A1 A2 Q R P1 P2 M N eq1 eq2 eq3 eq4

/-- On generators the isomorphism is `x ↦ x * Q`. -/
theorem equiv_mk (x : Fin 11 → ℤ) :
    equiv (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x ᵥ* Q) :=
  cokerMap_mk A1 A2 Q P1 eq1 x

end PsiS3

open SNFCert.BC in
/-- **`Ψ`-induced isomorphism for `S₃`, `n = 2`:** the group presented by Julia's Theorem 5.2 matrix
(10 × 7) is isomorphic to `BCModel 2 s3E`, by an isomorphism whose map on generators is `PsiS3.Q`
(`PsiS3.equiv`, up to the identification `BCModel 2 s3E = Coker (relMatrix 26 11 S3rows)`). -/
theorem thm52_S3_psi_iso :
    Nonempty (Coker (SparseMat.toMat 10 7 Data.Sparse.S3.A) ≃+ BCModel 2 s3E) := by
  have h : Nonempty (PresentedGroup 26 11 S3rows ≃+ Coker PsiS3.A2) := by
    refine ⟨?_⟩
    show Coker (relMatrix 26 11 S3rows) ≃+ _
    rw [← S3bc_A]
    exact PsiS3.equiv
  obtain ⟨e⟩ := PresentedGroup.nonempty_equiv_congr S3_shape.1 S3_shape.2 _ h
  exact ⟨e.symm⟩

end SNFCert.Roadmap

#print axioms SNFCert.Roadmap.thm52_S3_psi_iso
