import SNFCert.Cert.Cmd

/-!
# Demo 1 — `#snf_cert`: a certificate file becomes a theorem (and a corrupted one is rejected)

Run from the project root:  `lake env lean demo/Demo1_snf_cert.lean`

* The S₃ certificate comes from a TEXT file (`certs/snf_certificates.txt`, block `S_3`), produced by Julia/OSCAR (untrusted).
* The command parses it, builds a proof term and lets the Lean KERNEL check `U·A·V = D`, `U·Uinv = 1`, `V·Vinv = 1`.
* `#print axioms` shows what the theorem depends on: only the three standard axioms.
* Then a deliberately corrupted file (`s3_badA.txt`: one entry of `A` changed) is REJECTED.
  With the default options an (untrusted) pre-check gives a precise message; with `snfCert.precheck false` there is no
  help from the elaborator and the KERNEL itself rejects the generated proof.
-/

open SNFCert

/-! ## 1. The good certificate -/
#snf_cert "certs/snf_certificates.txt" block "S_3" as S3_demo
#check @S3_demo
#print axioms S3_demo

/-! ## 2. A corrupted certificate: the checker REJECTS (these two commands print `error:` on purpose) -/
#snf_cert "SNFCert/Cert/testdata/s3_badA.txt" as S3_bad

set_option snfCert.precheck false in
#snf_cert "SNFCert/Cert/testdata/s3_badA.txt" as S3_bad_kernel

-- nothing was declared by the failed commands:
#check S3_bad
