#!/bin/bash
# usage: run_timed.sh "<GAP group expr>" NMIN NMAX   (1 99 = no pruning = the student's algorithm)
SCR=$(dirname "$0")
gap -q -b -c "Read(\"$SCR/bcs_timed.g\"); G := $1; t := Runtime(); r := BCStructureTimed(G, $2, $3); Print(\"total BCStructureTimed ms: \", Runtime()-t, \"\\n\"); ReportTimes(); QUIT;" < /dev/null 2>&1 | grep -v '^#I'
