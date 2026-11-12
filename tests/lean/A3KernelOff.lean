import SNFCert.Lib.BCAuto

/-!
# A3 (review of Nov 2026): the three commands refuse to run when the kernel's type checker is switched off

Lives outside `SNFCert/` because the CI token gate (`scripts/ci.sh`, `forbidden`) rejects the option's name below
`SNFCert/`.  Run by `scripts/ci.sh` (`lake env lean tests/lean/A3KernelOff.lean`).  Before A3, with this option and
`snfCert.precheck false`, `#snf_cert` accepted a corrupt certificate and `#print axioms` did not show it.
-/

set_option linter.style.longLine false
open SNFCert SNFCert.Lib

set_option debug.skipKernelTC true in
/-- error: #snf_cert: refusing to run with `debug.skipKernelTC` set: the kernel check is the only thing that makes the resulting theorem trustworthy -/
#guard_msgs in
#snf_cert "SNFCert/Cert/testdata/target_rect.txt" as kOff1

set_option debug.skipKernelTC true in
set_option snfCert.precheck false in
/-- error: #snf_cert: refusing to run with `debug.skipKernelTC` set: the kernel check is the only thing that makes the resulting theorem trustworthy -/
#guard_msgs in
#snf_cert "SNFCert/Cert/testdata/target_rect.txt" dense as kOff2

/-- error: Unknown identifier `kOff1` -/
#guard_msgs in
#check kOff1

-- control: the same file without the option is accepted
/-- info: #snf_cert: kOn : 2×3, free rank 1, torsion [2, 6] -/
#guard_msgs in
#snf_cert "SNFCert/Cert/testdata/target_rect.txt" as kOn
