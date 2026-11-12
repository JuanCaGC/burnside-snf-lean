#!/usr/bin/env python3
"""Third oracle: run scripts/bc_direct_indep.py (BC_n(G) straight from the definition of section 4 of arXiv:2112.12801,
written without reading the Julia code or the Lean model) on small groups and compare the number of symbols and the
group with the values below.  Untrusted, like every script: it proves nothing; it detects an accidental change of
convention.  The expected values are the ones of section 6 of the paper and/or the Lean theorems named in the comments
(see docs/reports/review_2026_11/09_recompute.md).  usage: python3 scripts/third_oracle_check.py   (about 1 s)"""
import re
import subprocess
import sys
from pathlib import Path

EXPECTED = [  # (group, n, symbols, group structure as printed)
    ("C3", 2, 5, "Z^1"),                  # paper; Lean BC2_C3_generic
    ("C3", 3, 9, "0"),                    # Julia oracle
    ("C4", 2, 11, "Z^1"),                 # Julia oracle
    ("S3", 2, 11, "Z/2"),                 # paper; Lean BC2_S3
    ("S3", 3, 18, "0"),                   # paper
    ("D4", 2, 39, "(Z/2)^3"),             # paper
    ("D5", 2, 24, "(Z/2)^2"),             # paper; Lean thm52_D5_iso_BCModel
    ("D6", 2, 68, "(Z/2)^5 x Z/4"),       # paper (C2 x S3); Lean BC2_C2S3
    ("S4", 2, 107, "(Z/2)^3"),            # paper; Lean BC2_S4
    ("S4", 3, 205, "0"),                  # paper
    ("A5", 2, 209, "(Z/2)^3"),            # paper; Lean BC2_A5
]
LINE = re.compile(r"^(\S+)\s+n=(\d+)\s+symbols=\s*(\d+)\s+rows\(distinct\)=\s*\d+\s+BC = (.*?)\s+\[")


def main():
    script = Path(__file__).with_name("bc_direct_indep.py")
    args = [f"{g}:{n}" for g, n, _, _ in EXPECTED]
    p = subprocess.run([sys.executable, str(script)] + args, capture_output=True, text=True)
    if p.returncode != 0:
        print(p.stdout + p.stderr)
        print("third_oracle_check: FAIL (the script exited with", p.returncode, ")")
        return 1
    got = {}
    for line in p.stdout.splitlines():
        m = LINE.match(line)
        if m:
            got[(m.group(1), int(m.group(2)))] = (int(m.group(3)), m.group(4).strip())
    bad = 0
    for g, n, syms, grp in EXPECTED:
        r = got.get((g, n))
        ok = r == (syms, grp)
        bad += not ok
        print(f"  {'ok  ' if ok else 'FAIL'} BC_{n}({g}): expected {syms} symbols, {grp}; got {r}")
    print(f"third_oracle_check: {'FAIL' if bad else 'OK'} ({len(EXPECTED) - bad}/{len(EXPECTED)})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
