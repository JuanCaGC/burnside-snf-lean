#!/bin/bash
# Task R9: regenerate the FAST staged literals + theorems of SNFCert/BC/StageF/<GROUP>/*.lean (UNTRUSTED generator;
# the Lean kernel re-checks every theorem).  usage: scripts/regen_stage_f.sh GROUP [n [old]]
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
g=$1; n=${2:-2}; mode=${3:-}
mkdir -p "SNFCert/BC/StageF/$g"
lake env lean --run SNFCert/BC/StageGenF.lean "$g" "$n" "SNFCert/BC/StageF/$g" $mode
