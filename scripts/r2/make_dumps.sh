#!/bin/bash
# R2: regenerate the GAP dumps used by the benchmarks (needs `gap` on PATH). usage: make_dumps.sh OUTDIR
O=${1:-/tmp/dumps}; mkdir -p "$O"; S=$(dirname "$0")
for spec in "S3|SymmetricGroup(3)" "S4|SymmetricGroup(4)" "S5|SymmetricGroup(5)" "S6|SymmetricGroup(6)" "S7|SymmetricGroup(7)" "S8|SymmetricGroup(8)" "S9|SymmetricGroup(9)" \
  "A5|AlternatingGroup(5)" "A6|AlternatingGroup(6)" "C2xS3|Group((1,2,3,4,5,6),(1,6)(2,5)(3,4))" "D4|DihedralGroup(IsPermGroup,8)" \
  "He3|Image(IsomorphismPermGroup(ExtraspecialGroup(27,\"+\")))" "He5|Image(IsomorphismPermGroup(ExtraspecialGroup(125,\"+\")))" \
  "He7|Image(IsomorphismPermGroup(ExtraspecialGroup(343,\"+\")))" "He11|Image(IsomorphismPermGroup(ExtraspecialGroup(1331,\"+\")))" \
  "C2e4|ElementaryAbelianGroup(IsPermGroup,16)" "C2e5|ElementaryAbelianGroup(IsPermGroup,32)" "PSL28|PSL(2,8)" "M11|MathieuGroup(11)" "D31|DihedralGroup(IsPermGroup,62)"; do
  bash "$S/run_dump.sh" "${spec#*|}" "$O/${spec%%|*}.txt"
done
