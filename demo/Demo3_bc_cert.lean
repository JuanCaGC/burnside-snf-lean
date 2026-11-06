import SNFCert.Lib.BCAuto

/-!
# Demo 3 — `#bc_cert`: from a GROUP FILE to a theorem about `BC_2(G)`

Run from the project root:  `lake env lean demo/Demo3_bc_cert.lean`

* `tests/golden/S3.group` is a Cayley table of S₃ (plain text).  `tests/golden/S3.cert` is an SNF certificate (Julia, untrusted)
  for the relation matrix of `BC_2(S₃)`.
* The command adds `S3_demo.table`, `S3_demo.isGroup` and the theorem `S3_demo : BC_2(G) ≃+ ℤ^f × Π ℤ/dᵢ`; the KERNEL
  recomputes the relation matrix of the model from the table and checks that it IS the certificate's `A`.
* Negative: a certificate with a tampered `A` is rejected, and nothing remains declared.
-/

open SNFCert

#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/S3.cert" as S3_demo
#check @S3_demo
#check (S3_demo.isGroup : S3_demo.table.IsGroupTab)
#print axioms S3_demo

-- A tampered certificate (error on purpose):
#bc_cert group "tests/golden/S3.group" n 2 cert "tests/golden/bad_A.cert" as S3_bad
#check S3_bad
