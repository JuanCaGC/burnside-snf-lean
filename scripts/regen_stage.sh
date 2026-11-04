#!/bin/bash
# Task C7: regenerate the staged literals + `computation = literal` theorems of SNFCert/BC/Stage/<GROUP>.lean
# (UNTRUSTED generator; the Lean kernel re-checks every theorem).  usage: scripts/regen_stage.sh GROUP [n]
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
g=$1; n=${2:-2}
tmp=$(mktemp)
lake env lean --run SNFCert/BC/StageGen.lean "$g" "$n" > "$tmp"
# drop any compiler messages that precede the generated text
sed -n '/^-- GENERATED/,$p' "$tmp" > "SNFCert/BC/Stage/$g.lean"
rm -f "$tmp"
