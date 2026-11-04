#!/usr/bin/env python3
"""R5: integral structure of the U-coinvariants of B_2(F_p^2) and of the 'symbol group'
   M_ord = Z[F_p^2 \\ 0] / ( (a1,a2) = (a1-a2,a2) + (a1,a2-a1)  for all a != 0 ),   M_sw = M_ord / ((a1,a2) = (a2,a1)).
Checks: (1) B_2(F_p^2)_U  ==  M_ord^{(p-1)/2} ?   (2) torsion of M_ord, M_sw vs B_2(Z/p)."""
import sys, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bn import coker_invariants, fmt

def M_ord(p, swap=False):
    pts = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0)]
    idx = {x: i for i, x in enumerate(pts)}
    rows = []
    for (a, b) in pts:
        r = {idx[(a, b)]: 1}
        for t in (((a - b) % p, b), (a, (b - a) % p)):
            if t != (0, 0): r[idx[t]] = r.get(idx[t], 0) - 1
        rows.append({k: v for k, v in r.items() if v})
        if swap and (b, a) != (a, b):
            rows.append({idx[(a, b)]: 1, idx[(b, a)]: -1})
    return coker_invariants(len(pts), [r for r in rows if r])

def B2_U(p):
    # unordered bases of F_p^2 modulo the unipotent group u_s : rows (a,c) -> (a, c + s a)
    def canon(rows): return tuple(sorted(rows))
    vecs = [(a, c) for a in range(p) for c in range(p) if (a, c) != (0, 0)]
    X = {}
    for r1 in vecs:
        for r2 in vecs:
            if (r1[0] * r2[1] - r1[1] * r2[0]) % p:
                k = canon((r1, r2))
                if k not in X: X[k] = len(X)
    rows = []
    for k in list(X):
        r1, r2 = k
        r = {X[k]: 1}
        for new in (canon((((r1[0] - r2[0]) % p, (r1[1] - r2[1]) % p), r2)), canon((r1, ((r2[0] - r1[0]) % p, (r2[1] - r1[1]) % p)))):
            r[X[new]] = r.get(X[new], 0) - 1
        rows.append({a: b for a, b in r.items() if b})
        u = canon(((r1[0], (r1[1] + r1[0]) % p), (r2[0], (r2[1] + r2[0]) % p)))   # x u_1
        rows.append({a: b for a, b in {X[k]: 1, X[u]: -1}.items() if b})
    return coker_invariants(len(X), [r for r in rows if r])

for p in [int(a) for a in sys.argv[1:]]:
    mo, ms = M_ord(p), M_ord(p, swap=True)
    bu = B2_U(p)
    print("p=%d\n  M_ord          = %s\n  M_ord/swap     = %s\n  B_2(F_p^2)_U   = %s\n  (p-1)/2 = %d copies of M_ord: rank %d, torsion %s" % (
        p, fmt(mo), fmt(ms), fmt(bu), (p - 1) // 2, (p - 1) // 2 * mo[0], "^%d" % ((p - 1) // 2)), flush=True)
