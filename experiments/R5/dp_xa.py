#!/usr/bin/env python3
"""R5: in B_2(Z/p)/(-1), find k(a) with x_a = k(a) * x_1 (test candidates k in [0,c), c=(p^2-1)/12)."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bn import *

def run(p):
    A = [1, p - 1]
    ncols, rows, idx = relations(p, 2, A)
    base = coker_invariants(ncols, rows)
    c = (p * p - 1) // 12
    x = {a: idx[canon((0, a), p, A)] for a in range(1, p)}
    out = {}
    for a in range(1, (p - 1) // 2 + 1):
        found = []
        for k in range(c):
            r = {}
            r[x[a]] = r.get(x[a], 0) + 1
            r[x[1]] = r.get(x[1], 0) - k
            r = {i: v for i, v in r.items() if v}
            if not r:
                found.append(k); continue
            if coker_invariants(ncols, rows + [r]) == base:
                found.append(k)
        out[a] = found
    return c, out

for p in [int(a) for a in sys.argv[1:]]:
    c, out = run(p)
    print("p=%d c=%d" % (p, c))
    for a, f in out.items():
        print("  a=%d : k in %s   (a^2=%d, a^-2 mod c? )" % (a, f, a * a))
