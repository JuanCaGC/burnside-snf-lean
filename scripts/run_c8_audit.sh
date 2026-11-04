#!/bin/bash
# Task C8: re-run the whole audit (Python part: seconds; Lean part: ~10 min, one Lean process at a time).
# usage: bash scripts/run_c8_audit.sh [py|lean|all]      (default: all)    Output: stdout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
what=${1:-all}
if [ "$what" = py ] || [ "$what" = all ]; then
  for cmd in groupfacts table sensitivity sensitivity-extra theta thetacond mutants cyclic; do
    echo "### python3 -I scripts/audit_bc_py.py $cmd"; python3 -I scripts/audit_bc_py.py $cmd
  done
fi
if [ "$what" = lean ] || [ "$what" = all ]; then
  echo "### lake build SNFCert.BC.AuditC8 SNFCert.BC.Export SNFCert.BC.GroupsS4C2S3"
  lake build SNFCert.BC.AuditC8 SNFCert.BC.Export SNFCert.BC.GroupsS4C2S3 2>&1 | grep -E "error|Build completed"
  echo "### Lean facts (|G|, D, #subgroups, #abelian, #chars)"
  for g in S3 S3a S3b C3 C4 C4a D5 D5a C2xS3 C2xS3a C2xS3b S4 S4a S4b C3xC3 C2xC4; do
    lake env lean --run SNFCert/BC/AuditC8Main.lean $g 2 facts; done
  echo "### Lean range checks (attack b, c): rowsInRangeOK, distinct symbols, thetaEquivOK"
  for c in "S3 2" "S3 3" "C3 2" "C3 3" "C4 2" "C4 3" "D5 2" "D5 3" "C2xS3 2" "C2xS3 3" "S4 2" "S4 3" "C3xC3 2" "C2xC4 2"; do
    set -- $c; lake env lean --run SNFCert/BC/AuditC8Main.lean $1 $2 range; done
  echo "### multiplication tables vs labels vs python groups (attack g)"
  python3 -I scripts/audit_compare_lean.py tab S3 S3a S3b C3 S4 S4a S4b C2xS3 C2xS3a C2xS3b C3xC3 C2xC4 C4 C4a D5 D5a
  echo "### symbols + row lattices (HNF) Lean vs python (step 2) and re-orderings (attack a)"
  python3 -I scripts/audit_compare_lean.py S3:2 S3:3 C3:2 S4:2 C2xS3:2 S3a:2 S3b:2 S3a:3 S3b:3 C2xS3a:2 C2xS3b:2 \
      S4a:2 S4b:2 C4a:2 D5a:2 C3xC3:2 C2xC4:2 C2xS3:3 S4:3 C3xC3:3 C2xC4:3
  echo "### Lean vs oracle files (C2's script, for completeness)"
  bash scripts/run_symbol_tests.sh
fi
