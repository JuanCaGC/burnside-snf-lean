import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bn import *
def prim_root(p):
    for g in range(2, p):
        if len({pow(g, e, p) for e in range(p - 1)}) == p - 1: return g
for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
    g = prim_root(p)
    r_full = B(p, 2, [g])
    sq = B(p, 2, [g * g % p]) if p > 3 else None   # quotient by squares (index-2 subgroup)
    print("p=%2d  B_2/(F_p^*) = %-26s | B_2/(squares) = %-40s | (p^2-1)/24=%d" % (p, fmt(r_full), fmt(sq), (p * p - 1) // 24), flush=True)
