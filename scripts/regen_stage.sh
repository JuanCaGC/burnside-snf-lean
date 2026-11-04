#!/bin/bash
# Task C7 / R1: regenerate the staged literals + `computation = literal` theorems of SNFCert/BC/Stage/<GROUP>.lean
# (UNTRUSTED generator; the Lean kernel re-checks every theorem).
# usage: scripts/regen_stage.sh GROUP [n [split]]
#   without `split`: one file SNFCert/BC/Stage/GROUP.lean (as in C7);
#   with `split`   : SNFCert/BC/Stage/GROUPParts/{Lits,A1,A2,A3,B,C}.lean + the glue SNFCert/BC/Stage/GROUP.lean (Task R1),
#                    so that `lake build` can check the independent parts in parallel.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
g=$1; n=${2:-2}; mode=${3:-}
if [ "$mode" == "split" ]; then
  mkdir -p "SNFCert/BC/Stage/${g}Parts"
  lake env lean --run SNFCert/BC/StageGen.lean "$g" "$n" split "SNFCert/BC/Stage/${g}Parts" > /dev/null
else
  tmp=$(mktemp)
  lake env lean --run SNFCert/BC/StageGen.lean "$g" "$n" > "$tmp"
  # drop any compiler messages that precede the generated text
  sed -n '/^-- GENERATED/,$p' "$tmp" > "SNFCert/BC/Stage/$g.lean"
  rm -f "$tmp"
fi
