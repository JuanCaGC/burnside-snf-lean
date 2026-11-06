import SNFCert.Lib.BCCert

/-!
# Probe for Lake's tracking of the data files read by `#bc_cert` (Task A3)

`scripts/test_lake_data_deps.sh` removes (and restores) the final newline of `tests/golden/depcheck.group` (a copy of
`C3.group`) and of `tests/golden/depcheck.cert` (a copy of `C3.cert`) and checks that Lake recompiles THIS module when,
and only when, one of them changed.  `tests/golden` is the `input_dir` `goldenTests`, in `needs` of the library
`SNFCertBCCmdTests` (`lakefile.toml`).
-/

set_option linter.style.longLine false

#guard_msgs (drop info) in
#bc_cert group "tests/golden/depcheck.group" n 2 cert "tests/golden/depcheck.cert" as DepCheck_bc
