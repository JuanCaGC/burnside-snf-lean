#!/usr/bin/env python3
"""R5: find a minimal-L1 integer derivation of  x_a + x_{-a} - x_1 - x_{-1} = 0  in B_2(Z/p) from relations R2, R3 (ILP)."""
import sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

def build(p):
    pairs = {}
    def key(a, b):
        a %= p; b %= p
        return (min(a, b), max(a, b))
    for a in range(1, p):
        for b in range(a, p):
            pairs[(a, b)] = len(pairs)
    rows = []
    names = []
    for a in range(1, p):
        for b in range(1, p):
            if a == b: continue
            if a > b and False: pass
            r = {}
            for k, c in [(key(a, b), 1), (key(a - b, b), -1), (key(a, b - a), -1)]:
                r[pairs[k]] = r.get(pairs[k], 0) + c
            rows.append(r); names.append("R3(a=%d,b=%d): y{%d,%d}=y{%d,%d}+y{%d,%d}" % (a, b, a, b, (a-b)%p, b, a, (b-a)%p))
    for a in range(1, p):
        if (p - a) > a:
            rows.append({pairs[key(a, -a)]: 1}); names.append("R2: y{%d,%d}=0" % (a, p - a))
    return pairs, key, rows, names

def derive(p, a):
    pairs, key, rows, names = build(p)
    n = len(pairs); m = len(rows)
    A = np.zeros((n, m))
    for j, r in enumerate(rows):
        for i, c in r.items(): A[i, j] = c
    tgt = np.zeros(n)
    for k, c in [(key(a, a), 1), (key(-a, -a), 1), (key(1, 1), -1), (key(-1, -1), -1)]:
        tgt[pairs[k]] += c
    # lambda = lp - lm
    Aeq = np.hstack([A, -A])
    res = milp(c=np.ones(2 * m), constraints=LinearConstraint(Aeq, tgt, tgt), integrality=np.ones(2 * m),
               bounds=Bounds(0, 50))
    if res.status != 0:
        return None
    lam = np.round(res.x[:m] - res.x[m:]).astype(int)
    return [(int(l), names[j]) for j, l in enumerate(lam) if l]

p, a = int(sys.argv[1]), int(sys.argv[2])
d = derive(p, a)
print("p=%d a=%d : %s" % (p, a, "no derivation found" if d is None else ""))
for l, nm in (d or []): print("  %+d * %s" % (l, nm))
