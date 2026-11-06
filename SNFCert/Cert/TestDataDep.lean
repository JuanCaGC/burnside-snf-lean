import SNFCert.Cert.Cmd

/-!
# Probe for Lake's tracking of the data files read by `#snf_cert` (Task A3)

`scripts/test_lake_data_deps.sh` removes (and restores) the final newline of `SNFCert/Cert/testdata/depcheck_snf.txt` and
checks that Lake recompiles THIS module when, and only when, the file changed.  That works because the file lies in the
`input_dir` `certTestdata`, which is in `needs` of the library `SNFCertCertTests` (`lakefile.toml`).  Do not use this file
for anything else; it is a copy of `edge_ok.txt` (diag(2,3)).
-/

set_option linter.style.longLine false

#guard_msgs (drop info) in
#snf_cert "SNFCert/Cert/testdata/depcheck_snf.txt" as DepCheck_snf
