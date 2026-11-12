#!/bin/bash
# Generate certificates of Julia's matrices for scaling tests (needs Julia + OSCAR, read-only use of ~/Groups/bc).
set -u
cd "$(dirname "$0")/.."
J="julia --project=/Users/juancagc/Groups/bc scripts/gen_cert.jl"
echo "=== S5";  $J S5 2 certs/s5_n2.txt "(Z/2)^6 × Z/4"
echo "=== A5";  $J A5 2 certs/a5_n2.txt "(Z/2)^3"
echo "=== D5";  $J D5 2 certs/d5_n2.txt
echo "=== D7";  $J D7 2 certs/d7_n2.txt
echo "=== S6";  $J S6 2 certs/s6_n2.txt "(Z/2)^31 × (Z/4)^3 × Z/8"
echo FINISHED
