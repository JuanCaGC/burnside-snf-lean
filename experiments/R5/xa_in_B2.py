import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bn import *
def same(ncols, rows, base, r):
    r = {i: v for i, v in r.items() if v}
    return (not r) or coker_invariants(ncols, rows + [r]) == base
for p in [5, 7, 11, 13]:
    ncols, rows, idx = relations(p, 2, [1])
    base = coker_invariants(ncols, rows)
    x = {a: idx[canon((0, a), p, [1])] for a in range(1, p)}
    ok = True
    for a in range(1, p):
        r = {}
        for (i, c) in [(x[a], 1), (x[p - a], 1), (x[1], -1), (x[p - 1], -1)]:
            r[i] = r.get(i, 0) + c
        ok &= same(ncols, rows, base, r)
    print(p, "x_a + x_{-a} = x_1 + x_{-1} in B_2(Z/p) for all a:", ok)
