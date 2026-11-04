#!/bin/bash
# Idempotent bootstrap for a fresh Linux/macOS container: Lean (elan) + Mathlib cache + smoke build.
# Needs network access to: github.com, raw.githubusercontent.com, releases.lean-lang.org,
# cache.mathlib.org (and whatever host it redirects to, e.g. lakecache.blob.core.windows.net).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v elan >/dev/null 2>&1; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
fi
# NOTE: this script deliberately does not edit shell profiles. In later shells run
#   export PATH="$HOME/.elan/bin:$PATH"
# (the elan installer itself normally adds that to the profile of a fresh container).
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
lake build SNFCert.Core          # smoke test: Mathlib import + first project module
echo "bootstrap OK: $(lean --version)"
