#!/bin/bash
# Task C2 Step D: Lean model -> relation matrix -> UNTRUSTED SNF producer -> certs/ text -> Lean data module.
# usage: scripts/regen_bc_data.sh GROUP N DATANAME     e.g.  scripts/regen_bc_data.sh S3 2 BCModelS3
# Trust: only the Lean kernel check in SNFCert/BC/BC2S3.lean matters; every file written here is untrusted.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
g=$1; n=$2; name=$3
tmp=$(mktemp)
lake env lean --run SNFCert/BC/Dump.lean "$g" "$n" matrix > "$tmp"
python3 scripts/snf_py.py "$tmp" "certs/bc_model_${g,,}_n$n.txt" --name "$name" --nn "$n"
python3 scripts/export_snf.py "certs/bc_model_${g,,}_n$n.txt" "SNFCert/Data/$name.lean"
rm -f "$tmp"
