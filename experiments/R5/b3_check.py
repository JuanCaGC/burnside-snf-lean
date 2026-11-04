import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bn import *
res = []
for p in [int(a) for a in sys.argv[1:]]:
    r2, t2 = B(p, 2); r3, t3 = B(p, 3)
    g = (p - 5) * (p - 7) // 24
    print("p=%2d  B_2: rank %3d tors %-22s | B_3: rank %3d tors %-22s | g(X1)=%3d  rank B3==g: %s  rank B2==g+(p-1)/2: %s  tors B3==tors B2: %s" % (
        p, r2, fmt((0, t2)), r3, fmt((0, t3)), g, r3 == g, r2 == g + (p - 1) // 2, t2 == t3), flush=True)
