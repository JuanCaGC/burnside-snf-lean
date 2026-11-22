import SNFCert.Cert.Cmd

/- Independent audit probe. Expected: all three commands ought to accept the same 0×2 matrix.
The middle command exposes a false-negative in checkTarget when a dimension is not a raw numeral.
Run from repository root; this file intentionally contains a command expected to error. -/

/-- REVIEW: audit-only name for the number of columns; it is definitionally equal to 2. -/
def auditColumns : Nat := 2

#snf_cert "SNFCert/Cert/testdata/edge_zero_rows.txt"
  target (0 : Matrix (Fin 0) (Fin 2) ℤ) as auditLiteral

#snf_cert "SNFCert/Cert/testdata/edge_zero_rows.txt"
  target (0 : Matrix (Fin 0) (Fin auditColumns) ℤ) as auditNamed

set_option snfCert.precheck false in
#snf_cert "SNFCert/Cert/testdata/edge_zero_rows.txt"
  target (0 : Matrix (Fin 0) (Fin auditColumns) ℤ) as auditNamedKernel

#print axioms auditLiteral
#print axioms auditNamedKernel
