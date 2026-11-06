#!/usr/bin/env bash
# Rebuilds the downstream project from a clean `.lake/build` OF THE DOWNSTREAM PROJECT ONLY (the repo's own
# `.lake/build` and Mathlib are reused: nothing is cloned or compiled twice).  usage: bash experiments/downstream/run.sh
# Exit code 0 iff (1) the build succeeds, (2) the import closure only touches Core/Pres/BC, (3) no Mathlib compilation.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"
if [ ! -d ../../.lake/packages/mathlib ]; then
  echo "missing ../../.lake/packages/mathlib: run 'lake exe cache get' in the repo root first (or symlink .lake/packages)"; exit 2
fi
python3 closure.py --assert-light
rm -rf .lake/build
LOG="${TMPDIR:-/tmp}/downstream_build_$$.log"
t0=$(date +%s)
# A6 (audit 2): the exit status of `lake build` must not be hidden by a pipeline (`... | grep || true` made PIPESTATUS[0] always 0).
# So: build into the log first, remember its status, and only then filter the log for display.
set +e
lake build > "$LOG" 2>&1
rc=$?
set -e
{ grep -E "error|Build completed|#snf_cert|#bc_cert|axioms" "$LOG" || true; } | cut -c1-220
echo "downstream lake build: exit $rc, $(( $(date +%s) - t0 ))s (log: $LOG)"
[ "$rc" -eq 0 ] || exit "$rc"
if grep -qE "Built Mathlib\.|Compiling Mathlib|Building Mathlib\." "$LOG"; then echo "FAIL: Mathlib was compiled"; exit 1; fi
if grep -qE "Built SNFCert\.(Instances|Data|Modular|Roadmap|Spike|BC\.BC2|Axioms)" "$LOG"; then echo "FAIL: heavy SNFCert layer compiled"; exit 1; fi
python3 closure.py
echo "downstream: OK"
