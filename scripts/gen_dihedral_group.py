#!/usr/bin/env python3
"""Write the Cayley table of the dihedral group D_p (order 2p) in the GROUP 1 format (docs/spec/formats.md).

UNTRUSTED producer (Lean re-decides the group axioms of the table with the kernel).  Reproduces byte-for-byte the
layout of `scripts/julia/group_io.jl::write_group`: elements = permutations of 1..p sorted by image list, right action
(`a*b` = first a, then b), generators = [rotation, reflection] as 0-based indices.
usage: python3 scripts/gen_dihedral_group.py P OUT [LABEL]
"""
import sys

def main():
    p = int(sys.argv[1]); out = sys.argv[2]; label = sys.argv[3] if len(sys.argv) > 3 else f"D{p}"
    rot = tuple((i % p) + 1 for i in range(1, p + 1))            # i -> i+1
    ref = tuple(((2 - i) % p) or p for i in range(1, p + 1))      # i -> 2-i  (1 fixed)
    def comp(a, b): return tuple(b[a[x] - 1] for x in range(p))   # first a, then b
    ident = tuple(range(1, p + 1))
    els = {ident}; frontier = [ident]
    while frontier:
        g = frontier.pop()
        for s in (rot, ref):
            h = comp(g, s)
            if h not in els: els.add(h); frontier.append(h)
    es = sorted(els)
    assert len(es) == 2 * p and es[0] == ident
    idx = {g: i for i, g in enumerate(es)}
    lines = ["GROUP 1", f"order {len(es)}", "table"]
    for a in es: lines.append(" ".join(str(idx[comp(a, b)]) for b in es))
    lines.append(f"permutations {p}")
    for g in es: lines.append(" ".join(map(str, g)))
    lines.append("generators 2")
    lines.append(f"{idx[rot]} {idx[ref]}")
    lines.append(f"label {label}")
    open(out, "w").write("\n".join(lines) + "\n")

main()
