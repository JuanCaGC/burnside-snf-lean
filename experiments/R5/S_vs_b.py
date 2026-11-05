import sys
sys.argv = ['x', '7']
exec(open('borel_reduction.py').read().split("p = int(sys.argv[1])")[0])
exec(open('chars.py').read().split("for p in [int(a)")[0])
import numpy as np
for p in [int(a) for a in __import__('os').environ.get('PS', '7 11 13').split()]:
    g0 = prim_root(p)
    dlog = {pow(g0, e, p): e for e in range(p - 1)}
    z = np.exp(2j * np.pi / (p - 1))
    globals()['g0'] = g0
    b = dims(p)                                   # dims of B_2(Z/p)^chi_j over F_l (chars.py), chi_j = omega^j
    print("p=%d: k : dim S(omega^k,+1), dim S(omega^k,-1) | b(k)=dim B_2(Z/p)^{omega^k}" % p)
    for k in range(p - 1):
        sp, sm = mult(p, k, 1, dlog, z), mult(p, k, -1, dlog, z)
        # b(chi) for chi=omega^k (chars.py uses its own primitive root & root of unity: same dlog convention up to Galois conjugation; compare multiset by symmetry k <-> -k)
        print("   k=%2d : %d , %d | b=%d  b(-k)=%d  ->  S+ - b = %d ,  S- - b = %d" % (k, sp, sm, b[k], b[(-k) % (p - 1)], sp - b[k], sm - b[k]), flush=True)
