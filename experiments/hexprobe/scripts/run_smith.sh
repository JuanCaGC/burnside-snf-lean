#!/bin/bash
# Time hex's `by smith` (producer + kernel check) on the literal matrices. usage: run_smith.sh NAME...
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
for N in "$@"; do
  lake build HexProbe.Matrix.$N >/dev/null 2>&1
  s=$(date +%s.%N)
  lake env lean HexProbe/Smith/$N.lean > logs/smith_$N.log 2>&1; rc=$?
  e=$(date +%s.%N)
  printf "%s rc=%s wall=%.1fs\n" "$N" "$rc" "$(echo "$e - $s" | bc)" | tee -a logs/smith_wall.txt
done
