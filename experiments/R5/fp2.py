import sys, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from babel import B
from bn import fmt
for p in [int(a) for a in sys.argv[1:]]:
    t0 = time.time()
    r = B([p, p], 2)
    print("B_2(F_%d^2) = %s   (%.1fs)" % (p, fmt(r), time.time() - t0), flush=True)
