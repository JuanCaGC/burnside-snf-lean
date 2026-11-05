import SNFCert.Cert.Cmd
import SNFCert.Data.Sparse.S6

/-! # `#snf_cert` on S₆ (591 × 259), sparse design (Task L1).  `certs/s6_n2.txt`; group `(ℤ/2)³¹ × (ℤ/4)³ × ℤ/8`.
Reads the 2.2 MB text file; ≈ 30 s and 2 GB (see `docs/reports/L1_snf_cert_cmd.md`). -/

set_option linter.style.longLine false
set_option linter.hashCommand false

open SNFCert SNFCert.Sparse

#snf_cert "certs/s6_n2.txt" as S6_group

/-- info: 'S6_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms S6_group

-- the statement-level cross-check unifies two 591-row literals: needs a deeper recursion limit
set_option maxRecDepth 100000 in
example : Nonempty (Coker (SparseMat.toMat 591 259 Data.Sparse.S6.A) ≃+
    (Fin 0 → ℤ) × Π i : Fin (List.replicate 31 2 ++ List.replicate 3 4 ++ [8] : List ℕ).length,
      ZMod ((List.replicate 31 2 ++ List.replicate 3 4 ++ [8] : List ℕ).get i)) :=
  S6_group
