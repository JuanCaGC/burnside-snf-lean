import SNFCert.Spike.Data
open Matrix
def toMat (m n : ℕ) (L : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => (L.getD i []).getD j 0
open SNFCert.Data.S4
theorem s4_mat : toMat 54 54 U * toMat 54 32 A * toMat 32 32 V = toMat 54 32 D := by decide +kernel
