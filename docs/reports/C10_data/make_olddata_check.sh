#!/bin/bash
# C10 Q1: Lean-level proof that the dense data of the pre-merge commit e261bba equals the data now in SNFCert/Data/{Snf,C2S3}.lean.
# Writes the pre-merge Data files (namespace renamed to OldData) + three `decide +kernel` equalities into $1 and compiles it (~70 s).
# usage: bash docs/reports/C10_data/make_olddata_check.sh /some/scratch/OldData.lean
set -euo pipefail
cd "$(dirname "$0")/../../.."
export PATH="$HOME/.elan/bin:$PATH"
out=$1
{
echo 'import SNFCert'; echo 'set_option maxHeartbeats 0'
for f in Snf C2S3; do
  git show e261bba:SNFCert/Data/$f.lean | grep -v '^import Mathlib' | grep -v '^set_option maxHeartbeats' \
    | sed 's/namespace SNFCert\.Data\./namespace OldData./; s/end SNFCert\.Data\./end OldData./'
done
for g in S3:S3 S4:S4 C2S3:C2xS3; do
  n=${g%%:*}; ns=${g##*:}
  echo "theorem old_eq_new_$n : OldData.$ns.A = SNFCert.Data.$ns.A ∧ OldData.$ns.U = SNFCert.Data.$ns.U ∧ OldData.$ns.V = SNFCert.Data.$ns.V ∧"
  echo "    OldData.$ns.D = SNFCert.Data.$ns.D ∧ OldData.$ns.Uinv = SNFCert.Data.$ns.Uinv ∧ OldData.$ns.Vinv = SNFCert.Data.$ns.Vinv := by decide +kernel"
  echo "#print axioms old_eq_new_$n"
done
} > "$out"
lake env lean "$out" 2>&1 | grep -v 'exceeds the 100\|^$\|linter\|Note:'
