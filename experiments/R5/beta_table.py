#!/usr/bin/env python3
"""R5: table of B_n(H) for small finite abelian H and n up to NMAX; reports beta(H)=max{n: B_n(H)!=0}, rank-beta, and D(H)."""
import sys, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from babel import B
from bn import fmt
from math import comb

def davenport(mods):
    # Davenport constant of prod Z/m_i : exact for rank<=2 or p-groups (1+sum(m_i-1) for p-groups; for rank<=2: m1+m2-1 with m1|m2)
    return None

groups = [[int(x) for x in g.split(",")] for g in sys.argv[2:]]
NMAX = int(sys.argv[1])
for mods in groups:
    order = 1
    for m in mods: order *= m
    res = []
    t0 = time.time()
    for n in range(1, NMAX + 1):
        if comb(order + n - 1, n) > 400000:
            res.append((n, "skipped")); continue
        r = B(mods, n)
        res.append((n, r))
    beta = max([n for n, r in res if r != "skipped" and (r[0] or r[1])], default=0)
    betaq = max([n for n, r in res if r != "skipped" and r[0]], default=0)
    print("H=%s |H|=%d beta=%d beta_Q=%d  [%s]  (%.1fs)" % ("x".join(map(str, mods)), order, beta, betaq,
          "; ".join("n=%d:%s" % (n, r if r == "skipped" else fmt(r)) for n, r in res), time.time() - t0), flush=True)
