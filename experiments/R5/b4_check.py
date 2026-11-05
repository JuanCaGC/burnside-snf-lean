import sys, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bn import *
for p in [int(a) for a in sys.argv[1:]]:
    t0 = time.time()
    r, t = B(p, 4)
    print("p=%d B_4(Z/p) = %s  (%.0fs)" % (p, fmt((r, t)), time.time() - t0), flush=True)
