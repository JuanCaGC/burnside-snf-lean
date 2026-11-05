import sys
sys.argv_saved = sys.argv
sys.argv = ['x']
exec(open('mord.py').read().split("for p in [int(a)")[0])
from bn import *
for p in [int(a) for a in sys.argv_saved[1:]]:
    mo, ms = M_ord(p), M_ord(p, swap=True)
    r2, t2 = B(p, 2)
    print("p=%2d  M_ord = %-28s  M_ord/swap = %-44s  [B_2(Z/p) = rank %d tors %s ; (p^2-1)/24 = %d ; predicted rank M_ord = (p^2+23)/12+p-2 = %d]" % (
        p, fmt(mo), fmt(ms), r2, fmt((0, t2)), (p * p - 1) // 24, (p * p + 23) // 12 + p - 2), flush=True)
