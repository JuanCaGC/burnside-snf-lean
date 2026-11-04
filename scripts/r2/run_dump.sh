#!/bin/bash
# usage: run_dump.sh "<GAP expression for the group>" OUTFILE        (needs `gap` on PATH)
BC=${BC_DIR:-/home/user/burnside-snf-lean/vendor/groups/bc}
SCR=$(dirname "$0")
gap -q -b -c "Directory_BC := \"$BC\"; Read(\"$SCR/dump_bcstructure.g\"); G := $1; t := DumpStructure(G, \"$2\"); Print(\"GAP ms: \", t, \"\\n\"); QUIT;" 2>&1 | grep -v '^#I'
