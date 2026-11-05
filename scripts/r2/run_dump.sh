#!/bin/bash
# usage: [NMIN=2 NMAX=3] run_dump.sh "<GAP expression for the group>" OUTFILE        (needs `gap` on PATH; BC_DIR = dir of bc_structure.g)
BC=${BC_DIR:-/home/user/burnside-snf-lean/vendor/groups/bc}
SCR=$(dirname "$0")
gap -q -b -c "Directory_BC := \"$BC\"; ${NMIN:+NMIN := $NMIN; NMAX := $NMAX;} Read(\"$SCR/dump_bcstructure.g\"); G := $1; t := DumpStructure(G, \"$2\"); Print(\"GAP ms: \", t, \"\\n\"); QUIT;" 2>&1 | grep -v '^#I'
