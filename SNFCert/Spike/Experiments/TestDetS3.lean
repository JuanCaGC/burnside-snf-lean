import SNFCert.Spike.Data
open Matrix
def toMat (m n : ℕ) (L : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => (L.getD i []).getD j 0
open SNFCert.Data.S3
-- V is 7x7 (5040 permutations in Mathlib's Leibniz det)
theorem s3_detV : (toMat 7 7 V).det = 1 := by decide +kernel
