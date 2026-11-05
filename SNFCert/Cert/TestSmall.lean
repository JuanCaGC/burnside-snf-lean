import SNFCert.Cert.Cmd
import SNFCert.Data.Sparse.S3
import SNFCert.Data.Sparse.S4
import SNFCert.Data.Sparse.C2xS3

/-!
# Positive tests of `#snf_cert`: S₃, S₄, C₂×S₃ (Task L1)

The certificates are read from the *text files* of `certs/` (`snf_certificates.txt` contains the blocks `S_3` and `S_4`
without `Uinv`/`Vinv`, which the command computes and the kernel re-checks; `c2s3_certificate.txt` has them).

Each generated theorem is also checked against the Python-exporter pipeline (`SNFCert/Data/Sparse/*.lean`, Task C1):
the *statement* about the matrix read by the command is accepted, by `exact`, as a statement about
`Data.Sparse.X.A`, i.e. the Lean parser and `scripts/export_snf_sparse.py` produced the same matrix `A`.
`#print axioms` of every generated theorem: `propext`, `Classical.choice`, `Quot.sound` only.
-/

set_option linter.style.longLine false
set_option linter.hashCommand false

open SNFCert SNFCert.Sparse

#snf_cert "certs/snf_certificates.txt" block "S_3" as S3_group
#snf_cert "certs/snf_certificates.txt" block "S_4" as S4_group
#snf_cert "certs/c2s3_certificate.txt" as C2S3_group
-- design (a), dense Mathlib matrices in the kernel (S₃ only: S₄ needs 92 s / 10 GB, C₂×S₃ > 13 GB, see the report)
#snf_cert "certs/snf_certificates.txt" block "S_3" dense as S3_group_dense

-- paths are resolved against the working directory first, then against the directory of this file
#snf_cert "testdata/s3.txt" as S3_group_relpath

/-- info: 'S3_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms S3_group
/-- info: 'S4_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms S4_group
/-- info: 'C2S3_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms C2S3_group
/-- info: 'S3_group_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms S3_group_dense

/-! ## Same matrix as the exporter pipeline (statement-level cross-check) -/

example : Nonempty (Coker (SparseMat.toMat 10 7 Data.Sparse.S3.A) ≃+
    (Fin 0 → ℤ) × Π i : Fin ([2] : List ℕ).length, ZMod (([2] : List ℕ).get i)) := S3_group

example : Nonempty (Coker (SparseMat.toMat 54 32 Data.Sparse.S4.A) ≃+
    (Fin 0 → ℤ) × Π i : Fin ([2, 2, 2] : List ℕ).length, ZMod (([2, 2, 2] : List ℕ).get i)) := S4_group

example : Nonempty (Coker (SparseMat.toMat 59 42 Data.Sparse.C2xS3.A) ≃+
    (Fin 0 → ℤ) × Π i : Fin ([2, 2, 2, 2, 2, 4] : List ℕ).length, ZMod (([2, 2, 2, 2, 2, 4] : List ℕ).get i)) :=
  C2S3_group

/-- The generated statement is exactly the statement of the proposed public theorem: `Nonempty (Coker … ≃+ ℤ^f × Π ℤ/Tᵢ)`. -/
example : ∃ (m n : ℕ) (A : SparseMat) (f : ℕ) (T : List ℕ),
    Nonempty (Coker (SparseMat.toMat m n A) ≃+ (Fin f → ℤ) × Π i : Fin T.length, ZMod (T.get i)) :=
  ⟨_, _, _, _, _, S4_group⟩
