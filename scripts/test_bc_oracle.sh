#!/usr/bin/env bash
# Manual end-to-end test of `#bc_auto` with the REAL producers (not part of CI: needs Julia+Oscar and/or Python).
# usage: bash scripts/test_bc_oracle.sh [julia|python|auto]     (default: python; set SNFCERT_JULIA / SNFCERT_JULIA_PROJECT / JULIA_DEPOT_PATH for julia)
set -eu
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
which="${1:-python}"
cache="$(mktemp -d)"
f="$(mktemp -d)/OracleE2E.lean"
cat > "$f" <<LEAN
import SNFCert.Lib.BCAuto
set_option snfCert.cacheDir "$cache"
set_option snfCert.oracle "$which"
set_option snfCert.verbose true
#bc_auto group "tests/golden/S3.group" n 2 as E2E_S3          -- MISS: runs the producer
#bc_auto group "tests/golden/S3.group" n 2 as E2E_S3_again    -- HIT: reads the cache
#bc_auto group "tests/golden/S3.group" n 2 check as E2E_S3_check
#bc_auto group "tests/golden/C3.group" n 2 as E2E_C3
#print axioms E2E_S3
LEAN
lake env lean "$f" 2>&1 | tee "$cache/out.txt"
grep -q "cache MISS" "$cache/out.txt" && grep -q "cache HIT" "$cache/out.txt" && ! grep -q "error" "$cache/out.txt" \
  && grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$cache/out.txt" && echo "ORACLE E2E: PASS ($which)"
