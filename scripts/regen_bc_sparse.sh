#!/bin/bash
# Task C7: Lean model -> relation matrix -> UNTRUSTED SNF producer -> certs/ text -> SPARSE Lean data module.
# usage: scripts/regen_bc_sparse.sh GROUP N DATANAME   e.g.  scripts/regen_bc_sparse.sh C2xS3 2 BCModelC2xS3
# Trust: only the Lean kernel checks matter; every file written here is untrusted data.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
g=$1; n=$2; name=$3
tmp=$(mktemp)
lake env lean --run SNFCert/BC/Dump.lean "$g" "$n" matrix > "$tmp"
python3 scripts/snf_py.py "$tmp" "certs/bc_model_${g,,}_n$n.txt" --name "$name" --nn "$n"
python3 scripts/export_snf_sparse.py SNFCert/Data/Sparse "certs/bc_model_${g,,}_n$n.txt"
rm -f "$tmp"
