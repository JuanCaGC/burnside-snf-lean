#!/bin/bash
# Task R9: staged relation rows (SNFCert/BC/StageF/<GROUP>/CoverLits.lean) -> matrix text -> UNTRUSTED SNF producer -> SPARSE Lean data.
# usage: scripts/regen_bc_sparse_f.sh GROUP N DATANAME   e.g.  scripts/regen_bc_sparse_f.sh A5 2 BCModelA5
# The dense intermediate certificate (37 MB for A5) goes to a temporary directory and is NOT kept.
# Trust: only the Lean kernel checks matter (`rowsAgree` against the staged `rowsL` + the sparse certificate check).
set -euo pipefail
cd "$(dirname "$0")/.."
g=$1; n=$2; name=$3
tmp=$(mktemp -d)
python3 scripts/stage_rows_to_matrix.py "SNFCert/BC/StageF/$g" "$tmp/matrix.txt"
python3 scripts/snf_py.py "$tmp/matrix.txt" "$tmp/${name}_n$n.txt" --name "$name" --nn "$n" --no-check
python3 scripts/export_snf_sparse.py SNFCert/Data/Sparse "$tmp/${name}_n$n.txt"
rm -rf "$tmp"
