#!/usr/bin/env bash
# Local CI: the same gates as ci/github-actions-ci.yml.  usage: bash scripts/ci.sh
# Env: CI_SKIP_BUILD=1 skips `lake build` (use only if the tree is already built and you re-run the other gates).
#      CI_SKIP_DOWNSTREAM=1 skips the experiments/downstream external-consumer build (A4).
#      CI_SKIP_AXIOMS=1 skips the (slow) re-elaboration of the audit files.
# One `lake build` at a time on a shared machine.  Exit code 0 iff every gate passes.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
LOG="${TMPDIR:-/tmp}/snfcert_ci_$$"; mkdir -p "$LOG"
fail=0; results=()
gate() {  # gate NAME CMD...
  local name="$1"; shift
  local t0; t0=$(date +%s)
  echo "=== [$name] $*"
  if "$@"; then results+=("PASS  $name ($(( $(date +%s) - t0 ))s)")
  else results+=("FAIL  $name ($(( $(date +%s) - t0 ))s)"); fail=1; fi
}

build() { lake build 2>&1 | tee "$LOG/build.log" | tail -5; [ "${PIPESTATUS[0]}" -eq 0 ]; }
forbidden() {
  # code, not docstrings/comments: `sorry`, `native_decide`, `axiom` / `unsafe` declarations.  Spike/ is excluded
  # (it contains the deliberate native_decide experiment, and is not imported by SNFCert.lean).
  local hits more
  hits=$(grep -rnE --include='*.lean' '(^|[^A-Za-z_.-])(sorry|native_decide)\b|^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?(axiom|unsafe)\b' \
         SNFCert SNFCert.lean SNFCertTests.lean ci demo 2>/dev/null | grep -v '^SNFCert/Spike/' \
         | grep -vE ':[0-9]+:[[:space:]]*(--|/-|\*)' || true)
  # other spellings of the same things: `admit`, the axiom `sorryAx` written out, `decide +native`, and the option that
  # switches the kernel off.  A name in backticks (documentation) is not a hit.  The ONE allowed file is the negative-test
  # fixture SNFCert/Cert/TestTarget.lean (targets depending on `sorryAx` that `#snf_cert` must reject); it is imported by
  # SNFCertTests.lean only, never by SNFCert.lean (checked by scripts/check_layers.py).  The two marked lines of
  # SNFCert/Cert/Cmd.lean are the guard that makes the commands REFUSE to run under that option (`refuseKernelOff`).
  more=$(grep -rnE --include='*.lean' '(^|[^A-Za-z_.`-])(sorryAx|admit)\b|decide[[:space:]]*\+native|skipKernelTC' \
         SNFCert SNFCert.lean SNFCertTests.lean ci demo 2>/dev/null | grep -v '^SNFCert/Spike/' \
         | grep -v '^SNFCert/Cert/TestTarget\.lean:' \
         | grep -vE '^SNFCert/Cert/Cmd\.lean:[0-9]+:.*-- ci-allow: kernel-off guard$' \
         | grep -vE ':[0-9]+:[[:space:]]*(--|/-|\*)' || true)
  hits="$hits$more"
  if [ -n "$hits" ]; then echo "$hits"; return 1; fi
  echo "no sorry / native_decide / admit / sorryAx / decide +native / skipKernelTC / axiom / unsafe in non-Spike Lean sources"
}
axioms() {
  : > "$LOG/axioms.txt"
  lake env lean SNFCert/Axioms.lean >> "$LOG/axioms.txt" 2>&1 || { tail -20 "$LOG/axioms.txt"; return 1; }
  lake env lean ci/AxiomsExtra.lean >> "$LOG/axioms.txt" 2>&1 || { tail -20 "$LOG/axioms.txt"; return 1; }
  # also every `#print axioms` that the build itself printed (only present when modules were compiled in this run)
  # (the whole log, not a line filter: Lean wraps long axiom lists over several lines)
  [ -f "$LOG/build.log" ] && cat "$LOG/build.log" >> "$LOG/axioms.txt"
  python3 scripts/axioms_gate.py --min 50 "$LOG/axioms.txt"
}
pytests() {
  python3 scripts/test_bc52.py --all > "$LOG/bc52.log" 2>&1 || { tail -20 "$LOG/bc52.log"; return 1; }
  tail -3 "$LOG/bc52.log"
  python3 -m unittest scripts.modcert.tests.test_cert_a scripts.modcert.tests.test_cert_b_st_chars \
          scripts.modcert.tests.test_validate_bn 2>&1 | tail -4
  [ "${PIPESTATUS[0]}" -eq 0 ] || return 1
  python3 -I scripts/test_audit_reparse.py > "$LOG/audit_tests.log" 2>&1 || { tail -20 "$LOG/audit_tests.log"; return 1; }
  tail -3 "$LOG/audit_tests.log"
}
# Independent exact checks of dense, sparse and text certificates, including mutations.
certaudit() { python3 -I scripts/audit_reparse.py --mutate 2>&1 | tee "$LOG/certaudit.log" | tail -4; [ "${PIPESTATUS[0]}" -eq 0 ]; }

if [ "${CI_SKIP_BUILD:-0}" = 1 ]; then results+=("SKIP  lake build"); else gate "lake build" build; fi
gate "forbidden tokens" forbidden
if [ "${CI_SKIP_AXIOMS:-0}" = 1 ]; then results+=("SKIP  axioms gate"); else gate "axioms gate" axioms; fi
gate "python suites" pytests
gate "certificate audit (independent, exact)" certaudit
gate "layer check" python3 scripts/check_layers.py
# D1: every line with REVIEW under SNFCert/ has an entry in the review packet (and the packet's line numbers are current), <1 s
gate "review packet coverage" python3 scripts/review_packet_check.py
gate "third oracle (direct definition, Python)" python3 scripts/third_oracle_check.py
# A3: every data file read by #snf_cert/#bc_cert/#bc_auto is a Lake build input (static coverage check, <1 s)
gate "data-file deps (static)" python3 scripts/check_data_deps.py
# A6: tests that are not imported by SNFCert.lean (they write below .lake/ and start python): producer time-out / cache publication
# of #bc_auto (fake producers in tests/golden/fake_oracle), ~15 s.
gate "bc_auto producer/cache tests" lake env lean SNFCert/Lib/TestBCAutoCache.lean
# A6: `target` with a user-declared axiom (the declaration is outside SNFCert/, where the token gate forbids `axiom`)
gate "target-axiom test" lake env lean tests/lean/A6TargetAxiom.lean
gate "kernel-off test" lake env lean tests/lean/A3KernelOff.lean
# A4: external-consumer test (~40 s warm: two small downstream files, no Mathlib/Examples compilation).  CI_SKIP_DOWNSTREAM=1 skips it.
if [ "${CI_SKIP_DOWNSTREAM:-0}" = 1 ]; then results+=("SKIP  downstream"); else
  gate "downstream project" bash experiments/downstream/run.sh
  # A6: the gate must FAIL on a deliberately broken consumer (negative test of run.sh)
  gate "downstream gate negative test" bash experiments/downstream/test_gate.sh
fi

# A3: behavioural test: changing ONE byte of a data file read by a command makes Lake rebuild the importing module, an unchanged
# file does not (3 main-package scenarios ~20 s; with the downstream scenarios ~1 min).  Runs after the downstream gate, which
# leaves the downstream project built.
if [ "${CI_SKIP_DOWNSTREAM:-0}" = 1 ]; then
  gate "lake data-file rebuild test" python3 scripts/test_lake_data_deps.py --skip-downstream
else
  gate "lake data-file rebuild test" python3 scripts/test_lake_data_deps.py
fi

echo; echo "================ CI summary ================"
printf '%s\n' "${results[@]}"
[ "$fail" -eq 0 ] && echo "CI: ALL GATES PASSED" || echo "CI: FAILED"
exit "$fail"
