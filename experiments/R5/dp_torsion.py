#!/usr/bin/env python3
"""R5: test hypotheses on T = torsion of Q=B_2(Z/p)/(-1):
   (a) 2 z_u = 0 for z_u={u,-2u}; (b) <z_u> has order 2^k, k=?; (c) Q/<z_u,x_1> torsion free; (d) <x_1> cap <z_u>."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bn import *
from math import log2

def tors_order(t):
    o = 1
    for x in t: o *= x
    return o

def run(p):
    A = [1, p - 1]
    ncols, rows, idx = relations(p, 2, A)
    base = coker_invariants(ncols, rows)
    x1 = idx[canon((0, 1), p, A)]
    z = {}
    for u in range(1, p):
        z[u] = idx[canon(tuple(sorted((u, (-2 * u) % p))), p, A)]
    zs = sorted(set(z.values()))
    # (a) 2 z_u = 0
    a_ok = all(coker_invariants(ncols, rows + [{zi: 2}]) == base for zi in zs)
    qz = coker_invariants(ncols, rows + [{zi: 1} for zi in zs])
    qzx = coker_invariants(ncols, rows + [{zi: 1} for zi in zs] + [{x1: 1}])
    oz = tors_order(base[1]) // tors_order(qz[1])   # |<z>|
    return base, a_ok, len(zs), oz, qz, qzx

for p in [int(a) for a in sys.argv[1:]]:
    base, a_ok, nz, oz, qz, qzx = run(p)
    print("p=%d  Q=%s | 2z_u=0 for all u: %s | #distinct z classes=%d | |<z>|=2^%.0f | Q/<z>=%s | Q/<z,x1>=%s"
          % (p, fmt(base), a_ok, nz, log2(oz), fmt(qz), fmt(qzx)))
