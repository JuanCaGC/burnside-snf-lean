#!/bin/bash
# BC_n(G) by the direct definition (scripts/audit_bc_py.py, third implementation) for small groups, n=1..4
cd "$(dirname "$0")/../.."
for g in C3 C4 S3 D5 C2xC2 C3xC3 C2xC4 D4 Q8 A4 C2xC2xC2 S4 C2xS3; do
  for n in 1 2 3 4; do
    printf "%s n=%s : " "$g" "$n"
    timeout 1500 python3 scripts/audit_bc_py.py coker $g $n 2>&1 | tail -1
  done
done
