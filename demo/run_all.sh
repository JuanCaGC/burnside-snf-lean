#!/usr/bin/env bash
# Runs the five demo files with timing (scripts/timeit.py) and prints one summary line each.
# Usage (from anywhere):  bash demo/run_all.sh          # needs a built `.lake` (lake exe cache get; lake build)
# Demos 1-3 contain DELIBERATE rejections, so `lean` exits with 1 there: "exit 1" is the EXPECTED status for them.
# Demos 4-5 only print statements/axioms: the expected status is "ok".
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
LIMIT="${DEMO_TIMEOUT:-600}"
fail=0
run() {  # file, expected status, what it shows
  local f="$1" want="$2" what="$3" out hdr status secs
  out=$(python3 scripts/timeit.py "$LIMIT" "$f" 2>&1)
  hdr=$(printf '%s\n' "$out" | grep -m1 '^=== ')
  status=$(printf '%s' "$hdr" | sed -e 's/^=== [^:]*: //' -e 's/ in [0-9.]*s$//')
  secs=$(printf '%s' "$hdr" | sed -e 's/.* in //')
  if [ "$status" = "$want" ]; then verdict="AS EXPECTED"; else verdict="UNEXPECTED (wanted '$want')"; fail=1; fi
  printf '%-28s %-8s %7s  %s  [%s]\n' "$(basename "$f")" "$status" "$secs" "$what" "$verdict"
  if [ -n "${DEMO_VERBOSE:-}" ]; then printf '%s\n' "$out"; fi
}
run demo/Demo1_snf_cert.lean "exit 1" "S3 certificate accepted; corrupted ones rejected (2 errors by design + 1 'unknown identifier')"
run demo/Demo2_target.lean   "exit 1" "target / strict: accepted + 2 rejections by design"
run demo/Demo3_bc_cert.lean  "exit 1" "#bc_cert on S3.group accepted; tampered cert rejected"
run demo/Demo4_bridge.lean   "ok"     "bridge_general statement + axioms"
run demo/Demo5_A5.lean       "ok"     "BC2_A5 statement + axioms (no recomputation)"
exit $fail
