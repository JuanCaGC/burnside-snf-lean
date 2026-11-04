#!/usr/bin/env python3
"""Task C8 step 2: compare the Lean model (`SNFCert/BC/Dump.lean`) with the independent Python implementation
`scripts/audit_bc_py.py`: (1) symbol sets, (2) row lattices (canonical HNF after matching columns by symbol),
(3) cokernels.   Needs the Lean modules built (`lake build SNFCert.BC.Export SNFCert.BC.GroupsS4C2S3`).

usage: audit_compare_lean.py [GROUP:n ...]     (default: S3:2 S3:3 C3:2 S4:2 C2xS3:2)
Never run two Lean processes at once on a small box.
"""
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_bc_py as A  # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")


def lean(group, n, mode):
    env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
    out = subprocess.run(["lake", "env", "lean", "--run", "SNFCert/BC/Dump.lean", group, str(n), mode],
                         cwd=ROOT, env=env, capture_output=True, text=True)
    if out.returncode:
        raise SystemExit(f"lean failed: {out.stderr[:500]}")
    return out.stdout.splitlines()


def parse_line(ln):
    h, y, b = [x.split("=", 1)[1].strip() for x in ln.split("|")]
    perms = lambda t: tuple(tuple(int(v) for v in p.split()) for p in t.split(","))
    tabs = tuple(sorted(tuple(int(v) for v in p.split()) for p in b.split(",")))
    return (perms(h), perms(y), tabs)


def main():
    cases = sys.argv[1:] or ["S3:2", "S3:3", "C3:2", "S4:2", "C2xS3:2"]
    allok = True
    for c in cases:
        g, n = c.split(":")
        n = int(n)
        M = A.Model(A.make_group(g), n)
        mine = [parse_line(A.fmt_symbol(s)) for s in M.symbols]
        sym_lines = [ln for ln in lean(g, n, "symbols") if not ln.startswith("#")]
        theirs = [parse_line(ln) for ln in sym_lines]
        textual = sum(1 for a, b in zip(A.symbol_lines(M), sym_lines) if a == b)
        same_set = sorted(mine) == sorted(theirs) and len(set(theirs)) == len(theirs)
        # matrix text of Lean: columns in the order of its symbols
        mat = lean(g, n, "matrix")
        m, ncols = map(int, mat[0].split())
        lrows = [[int(x) for x in ln.split()] for ln in mat[1:1 + m]]
        assert ncols == len(theirs), (ncols, len(theirs))
        order = sorted(range(ncols), key=lambda i: theirs[i])          # canonical column order
        lean_rows = [{k: r[i] for k, i in enumerate(order) if r[i]} for r in lrows]
        pos = {s: k for k, s in enumerate(sorted(mine))}                # my symbols in the same canonical order
        my_rows = [{pos[mine[i]]: v for i, v in r.items()} for r in M.rows()]
        hl, hm = A.hnf(lean_rows, ncols), A.hnf(my_rows, ncols)
        cl, cm = A.coker_invariants(lean_rows, ncols), A.coker_invariants(my_rows, ncols)
        ok = same_set and hl == hm
        allok &= ok
        print(f"{'OK  ' if ok else 'FAIL'} {g} n={n}: symbols {len(mine)} vs {len(theirs)} (as sets equal: {same_set}; "
              f"identical text lines in same order: {textual}); Lean rows={m}, python rows={len(my_rows)}; "
              f"HNF equal: {hl == hm} ({len(hl)} pivots); coker Lean={A.fmt_coker(*cl)} python={A.fmt_coker(*cm)}")
    sys.exit(0 if allok else 1)


main()
