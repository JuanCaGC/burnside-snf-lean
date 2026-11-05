import SNFCert.Cert.Cmd
import SNFCert.Data.Sparse.S5

/-! # `#snf_cert` on S₅ (142 × 68), sparse design (Task L1).  `certs/s5_n2.txt`; group `(ℤ/2)⁶ × ℤ/4`. -/

set_option linter.style.longLine false
set_option linter.hashCommand false

open SNFCert SNFCert.Sparse

#snf_cert "certs/s5_n2.txt" as S5_group

/-- info: 'S5_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms S5_group

example : Nonempty (Coker (SparseMat.toMat 142 68 Data.Sparse.S5.A) ≃+
    (Fin 0 → ℤ) × Π i : Fin ([2, 2, 2, 2, 2, 2, 4] : List ℕ).length, ZMod (([2, 2, 2, 2, 2, 2, 4] : List ℕ).get i)) :=
  S5_group
