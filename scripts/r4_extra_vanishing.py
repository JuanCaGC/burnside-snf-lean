#!/usr/bin/env python3
"""R4: is the paper's (4.3) a CONSEQUENCE of (C),(V),(B2) on the model's presentation?
(4.3): (H,Y,b) = 0 if some nonempty I subset of positions has sum_{i in I} b_i = 0 in H^vee.
The paper (p.7) takes it from [8, Prop. 4.7] (a different paper) and uses it in the proof of Prop. 4.1; the Lean
model (SNFCert/BC/Model.lean) does NOT impose it.  This script adds (4.3) as extra rows to the relation lattice of
the direct definition and compares lattices (canonical HNF) with and without it.
Reuses scripts/audit_bc_py.py.  Usage: python3 -I scripts/r4_extra_vanishing.py [GROUP:N ...]
"""
import importlib.util
import sys
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("audit_bc_py", HERE / "audit_bc_py.py")
A = importlib.util.module_from_spec(spec)
sys.modules["audit_bc_py"] = A
spec.loader.exec_module(A)


def has_zero_subsum(beta, D, nH):
    zero = tuple([0] * nH)
    r = len(beta)
    for k in range(1, r + 1):
        for I in combinations(range(r), k):
            s = zero
            for i in I:
                s = A.vadd(s, beta[i], D)
            if s == zero:
                return True
    return False


def check(g, n):
    G = A.make_group(g)
    M = A.Model(G, n)
    N = len(M.symbols)
    R = M.rows(theta=True)
    extra = [{M.index[s]: 1} for s in M.symbols if has_zero_subsum(s[2], G.D, len(s[0]))]
    base = A.hnf(R, N)
    with_extra = A.hnf(R + extra, N)
    same = sorted(map(tuple, base)) == sorted(map(tuple, with_extra))
    c0 = A.fmt_coker(*A.coker_invariants(R, N)) if hasattr(A, "coker_invariants") else "?"
    print(f"{g:>8} n={n}: {N:4d} symbols, {len(extra):3d} symbols killed by (4.3) | lattice unchanged by (4.3): {same}"
          f" | coker = {c0}", flush=True)
    return same


if __name__ == "__main__":
    cases = [a.split(":") for a in sys.argv[1:]] or [
        ["S3", 2], ["S3", 3], ["S3", 4], ["C3", 2], ["C3", 3], ["C3", 4], ["C4", 2], ["C4", 3], ["C4", 4], ["D5", 2],
        ["D5", 3], ["S4", 2], ["S4", 3], ["C2xS3", 2], ["C2xS3", 3], ["C2xC2", 2], ["C2xC2", 3], ["C2xC2", 4],
        ["C3xC3", 2], ["C3xC3", 3], ["C2xC4", 2], ["C2xC4", 3], ["D4", 3], ["Q8", 3], ["A4", 3]]
    ok = True
    for g, n in cases:
        ok &= check(g, int(n))
    print("(4.3) is a consequence of (C),(V),(B2) in ALL tested cases" if ok else "(4.3) CHANGES THE LATTICE in some case")
