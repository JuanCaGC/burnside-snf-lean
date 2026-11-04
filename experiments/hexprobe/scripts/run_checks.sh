#!/bin/bash
# Time hex's `checkSmithList` (kernel, `decide +kernel`) on Julia's certificates. usage: run_checks.sh NAME...
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
for N in "$@"; do
  lake build HexProbe.Data.$N >/dev/null 2>&1
  s=$(date +%s.%N)
  lake env lean HexProbe/Check/$N.lean > logs/check_$N.log 2>&1; rc=$?
  e=$(date +%s.%N)
  printf "%s rc=%s wall=%.1fs\n" "$N" "$rc" "$(echo "$e - $s" | bc)" | tee -a logs/check_wall.txt
done
