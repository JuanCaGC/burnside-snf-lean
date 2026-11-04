import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bn import *
for p in [5, 7, 11, 13, 17, 19, 23]:
    ncols, rows, idx = relations(p, 2, [1])
    x = {a: idx[canon((0, a), p, [1])] for a in range(1, p)}
    extra = [{x[a]: 1, x[p - a]: -1} for a in range(1, (p + 1) // 2)]
    q = coker_invariants(ncols, rows + extra)
    b3 = B(p, 3)
    print("p=%2d  B_2/<x_a-x_-a> = %-32s  B_3 = %-32s  equal: %s" % (p, fmt(q), fmt(b3), q == b3))
