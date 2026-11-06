#!/usr/bin/env bash
# Negative test of the gate (A6, audit 2 finding 2): a deliberately broken downstream module must make run.sh FAIL.
# Before the fix `lake build | … || true` hid the status and run.sh printed `downstream: OK`.  usage: bash test_gate.sh  (~1 min)
# The consumer file Downstream/Snf.lean is restored on exit (also on Ctrl-C).
set -u
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")"
F=Downstream/Snf.lean
SAVE="${TMPDIR:-/tmp}/Snf.lean.a6save.$$"
cp "$F" "$SAVE"
trap 'cp "$SAVE" "$F"; rm -f "$SAVE"' EXIT
printf '\n/-- deliberately false: this makes the downstream build fail (test_gate.sh) -/\nexample : (1 : Nat) = 2 := by decide\n' >> "$F"
out=$(bash run.sh 2>&1); rc=$?
echo "$out" | tail -6
if [ "$rc" -eq 0 ] || echo "$out" | grep -q "^downstream: OK"; then echo "TEST FAILED: run.sh accepted a broken consumer (rc=$rc)"; exit 1; fi
echo "$out" | grep -q "error: Downstream/Snf.lean" || { echo "TEST FAILED: the failure was not the broken module"; exit 1; }
echo "test_gate: OK (run.sh failed with rc=$rc on a broken consumer)"
