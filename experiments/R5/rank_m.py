import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bn import *
from math import gcd
def phi(n): return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)
def cusps(N):
    if N < 5: return {1:1,2:2,3:2,4:3}[N]
    return sum(phi(d) * phi(N // d) for d in range(1, N + 1) if N % d == 0) // 2
def index_G1(N): # [PSL2:Gamma_1(N)]
    r = N * N
    for q in range(2, N + 1):
        if N % q == 0 and all(q % s for s in range(2, q)): r = r * (q * q - 1) // (q * q)
    return r // 2 if N > 2 else r
def genus_X1(N):
    if N < 5: return 0
    # genus formula for Gamma_1(N), N>=5: no elliptic points
    return 1 + index_G1(N) // 12 - cusps(N) // 2
import time
for m in range(3, 41):
    t0 = time.time()
    r, t = B(m, 2)
    r2, t2 = B(m, 2, [-1])
    print("m=%2d rank B2=%3d  rank B2/(-1)=%3d  g(X1)=%3d cusps=%3d  rank-g=%3d  cusps/2=%.1f  rank/(-1) - g = %d   [%.1fs]" % (m, r, r2, genus_X1(m), cusps(m), r - genus_X1(m), cusps(m) / 2, r2 - genus_X1(m), time.time() - t0), flush=True)
