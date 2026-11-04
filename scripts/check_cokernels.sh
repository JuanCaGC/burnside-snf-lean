#!/bin/bash
# Task C2, Step C (relations): cokernel of the Lean-built relation matrix vs. the values recorded
# from Julia's `bc_direct` (docs/spec/bc_definition.md §3).  Uses the untrusted snf_py.py only to READ OFF
# the invariants; nothing here is a proof (the proof for S3 is SNFCert/BC/BC2S3.lean).
# usage: scripts/check_cokernels.sh [GROUP:n:EXPECTED...]   EXPECTED = "free=F tors=[..]" (quote it)
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
tmp=$(mktemp -d)
cases=("$@")
[ ${#cases[@]} -eq 0 ] && cases=("C3:2:free=1 tors=[]" "C3:3:free=0 tors=[]" "C4:2:free=1 tors=[]" \
  "S3:2:free=0 tors=[2]" "S3:3:free=0 tors=[]" "D5:2:free=0 tors=[2, 2]" \
  "S4:2:free=0 tors=[2, 2, 2]" "C2xS3:2:free=0 tors=[2, 2, 2, 2, 2, 4]")
rc=0
for c in "${cases[@]}"; do
  IFS=: read -r g n want <<<"$c"
  start=$(date +%s)
  lake env lean --run SNFCert/BC/Dump.lean "$g" "$n" matrix > "$tmp/m.txt" || { echo "FAIL (Lean) $c"; rc=1; continue; }
  size=$(head -1 "$tmp/m.txt")
  got=$(python3 scripts/snf_py.py "$tmp/m.txt" "$tmp/o.txt" 2>&1 >/dev/null | sed -E 's/.*free rank ([0-9]+), torsion invariants (.*)/free=\1 tors=\2/')
  if [ "$got" == "$want" ]; then echo "OK   $g n=$n matrix $size : $got ($(( $(date +%s) - start )) s)"; else echo "FAIL $g n=$n matrix $size : got '$got', expected '$want'"; rc=1; fi
done
exit $rc
