#!/bin/bash
# Step C of task C2: Lean-enumerated symbols vs. the Julia oracle.  usage: scripts/run_symbol_tests.sh [CASE...]
# CASE = GROUP:n:oracle-suffix:count  (default: all supported cases)
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
out=$(mktemp -d)
cases=("$@")
[ ${#cases[@]} -eq 0 ] && cases=(S3:2:S3_n2:11 S3:3:S3_n3:18 C3:2:C3_n2:5 S4:2:S4_n2:107 C2xS3:2:C2xS3_n2:68)
rc=0
for c in "${cases[@]}"; do
  IFS=: read -r g n suf cnt <<<"$c"
  start=$(date +%s)
  lake env lean --run SNFCert/BC/Dump.lean "$g" "$n" symbols > "$out/$suf.txt" || { echo "FAIL (Lean error) $c"; rc=1; continue; }
  python3 scripts/compare_symbols.py "$out/$suf.txt" "certs/oracle/direct_symbols_$suf.txt" "$cnt" || rc=1
  echo "   ($c took $(( $(date +%s) - start )) s)"
done
exit $rc
