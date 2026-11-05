#!/usr/bin/env python3
"""Axioms gate: read Lean output (stdin or files) and fail unless every `#print axioms` line reports
only `propext, Classical.choice, Quot.sound` (or a subset, or no axioms).

usage: python3 scripts/axioms_gate.py [--min N] [FILE ...]      (stdin when no FILE)
Fails on: any other axiom (sorryAx, Lean.ofReduceBool, a user axiom, ...), a `sorry` warning, or fewer
than N audited declarations (default 1; guards against a gate that silently checks nothing).
"""
import re
import sys

OK = {"propext", "Classical.choice", "Quot.sound"}
DEPENDS = re.compile(r"'([^']+)' depends on axioms: \[(.*)\]")
NONE = re.compile(r"'([^']+)' does not depend on any axioms")


def main(argv):
    minimum, files = 1, []
    it = iter(argv)
    for a in it:
        if a == "--min":
            minimum = int(next(it))
        else:
            files.append(a)
    text = "".join(open(f, errors="replace").read() for f in files) if files else sys.stdin.read()
    seen, bad = {}, []
    for line in text.splitlines():
        if "declaration uses 'sorry'" in line or "uses sorry" in line:
            bad.append(("<sorry>", line.strip()))
        m = DEPENDS.search(line)
        if m:
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            seen[m.group(1)] = axs
            if not axs <= OK:
                bad.append((m.group(1), sorted(axs - OK)))
            continue
        m = NONE.search(line)
        if m:
            seen[m.group(1)] = set()
    nstd = sum(1 for s in seen.values() if s == OK)
    print(f"axioms_gate: {len(seen)} declarations audited "
          f"({nstd} with exactly the 3 standard axioms, {len(seen) - nstd} with fewer)")
    for name, why in bad:
        print(f"  BAD {name}: {why}")
    if len(seen) < minimum:
        print(f"  too few audited declarations: {len(seen)} < {minimum}")
        return 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
