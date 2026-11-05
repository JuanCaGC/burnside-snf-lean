import SNFCert.Cert.Cmd

/-! Downstream use 1: only `SNFCert.Cert.Cmd` (the `#snf_cert` command and its Core dependencies).
The matrix `M = [[1,2,3],[4,5,6]]` and its certificate `certs/mine.cert` belong to THIS project. -/

open SNFCert

def M : Matrix (Fin 2) (Fin 3) ℤ := !![1, 2, 3; 4, 5, 6]

-- plain form: the statement is about the matrix read from the file
#snf_cert "Downstream/certs/mine.cert" as M_plain

-- `target` form: the statement is about OUR matrix `M`; the kernel checks that the file's `A` is `M`
#snf_cert "Downstream/certs/mine.cert" target M as M_target

-- the dense design with an inline target also works from a downstream project
#snf_cert "Downstream/certs/mine.cert" dense target (!![1, 2, 3; 4, 5, 6] : Matrix (Fin 2) (Fin 3) ℤ) as M_dense

#check @M_plain
#check @M_target
#print axioms M_target
#print axioms M_plain
