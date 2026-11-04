import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bn import *
def tord(t):
    o = 1
    for x in t: o *= x
    return o
for p in [5, 7, 11, 13, 17, 19, 23]:
    ncols, rows, idx = relations(p, 2, [1])
    base = coker_invariants(ncols, rows)
    x = {a: idx[canon((0, a), p, [1])] for a in range(1, p)}
    s = {x[1]: 1, x[p - 1]: 1}
    q = coker_invariants(ncols, rows + [s])
    # E1 identity check: x_b + x_{b/2} + 2 N_b = 0
    ok = True
    for b in range(1, p):
        r = {}
        def add(i, c): r[i] = r.get(i, 0) + c
        add(x[b], 1); add(x[b * pow(2, -1, p) % p], 1)
        for a in range(1, p):
            a2 = (b - a) % p
            if a2 == 0 or a >= a2: continue
            add(idx[canon(tuple(sorted((a, a2))), p, [1])], 2)
        r = {i: v for i, v in r.items() if v}
        ok &= (not r) or coker_invariants(ncols, rows + [r]) == base
    print("p=%d  B2: %s | B2/<x_1+x_-1>: %s | rank same: %s | ord(x_1+x_-1) = %d | (p^2-1)/12 = %d | E1 holds: %s" % (
        p, fmt(base), fmt(q), q[0] == base[0], tord(base[1]) // tord(q[1]), (p * p - 1) // 12, ok))
