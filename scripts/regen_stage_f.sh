#!/bin/bash
# Task R9: regenerate the FAST staged literals + theorems of SNFCert/BC/StageF/<GROUP>/*.lean (UNTRUSTED generator;
# the Lean kernel re-checks every theorem).
# usage: scripts/regen_stage_f.sh GROUP [n [flag [flag]]]    GROUP in S4, C2xS3, A5; flags: `pieces` (cut the sorting step of
# joinStep into StepLits/StepP* parts; used for S4 and C2xS3, measured WORSE for A5), `old` (original statements, for A/B timing).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
g=$1; n=${2:-2}; f1=${3:-}; f2=${4:-}
mkdir -p "SNFCert/BC/StageF/$g"
lake env lean --run SNFCert/BC/StageGenF.lean "$g" "$n" "SNFCert/BC/StageF/$g" $f1 $f2
