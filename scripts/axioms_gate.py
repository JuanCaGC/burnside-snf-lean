#!/usr/bin/env python3
"""Axioms gate: read Lean output (stdin or files) and fail unless every `#print axioms` line reports
only `propext, Classical.choice, Quot.sound` (or a subset, or no axioms).

usage: python3 scripts/axioms_gate.py [--min N] [FILE ...]      (stdin when no FILE)
Fails on: any other axiom (sorryAx, Lean.ofReduceBool, a user axiom, ...), a `sorry` warning, a
`#print axioms` message that cannot be parsed, or fewer than N audited declarations (default 1; guards
against a gate that silently checks nothing).  Axiom lists that Lean wraps over several lines are read.
"""
import re
import sys

OK = {"propext", "Classical.choice", "Quot.sound"}
# Lean wraps long messages: the axiom list may span several lines, and a declaration name may end in `'`.
# The name is everything between the first quote and the LAST quote before ` depends on axioms`.
DEPENDS = re.compile(r"'(\S+)' depends on axioms: \[([^\]]*)\]")
NONE = re.compile(r"'(\S+)' does not depend on any axioms")
MARK = re.compile(r"depends on axioms|does not depend on any axioms")
# Lean 4.35 prints "declaration uses `sorry`" (backticks); older versions used straight quotes.
SORRY = re.compile(r"declaration uses [`'‘]?sorry")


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
        if SORRY.search(line):
            bad.append(("<sorry>", line.strip()))
    # whole-text matching, so that a list broken over several lines is still read
    for m in DEPENDS.finditer(text):
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        seen[m.group(1)] = axs
        if not axs <= OK:
            bad.append((m.group(1), sorted(axs - OK)))
    for m in NONE.finditer(text):
        seen[m.group(1)] = set()
    # every `#print axioms` message must have been parsed: an unparsed one is a failure, never a silent skip
    marks = len(MARK.findall(text))
    parsed = len(DEPENDS.findall(text)) + len(NONE.findall(text))
    if marks != parsed:
        bad.append(("<unparsed>", f"{marks - parsed} `#print axioms` message(s) could not be parsed"))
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
