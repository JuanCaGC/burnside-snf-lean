import SNFCert.Spike.Data
open Matrix
def toMat (m n : ℕ) (L : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => (L.getD i []).getD j 0
open SNFCert.Data.S3
theorem s3_mat : toMat 10 10 U * toMat 10 7 A * toMat 7 7 V = toMat 10 7 D := by decide +kernel
theorem s3_inv : toMat 10 10 U * toMat 10 10 Uinv = 1 := by decide +kernel
