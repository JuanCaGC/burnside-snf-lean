import sys
sys.argv = ['x', '7']
src_b = open('borel_reduction.py').read().split("p = int(sys.argv[1])")[0]
exec(src_b)
import numpy as np
srcm = open('glmult.py').read().split('if __name__')[0]
def pw_table(p):
    ns = {}
    exec(srcm, ns)
    # replicate run() but return the full table out[(a,b)] -> mult
    g0 = ns['prim_root'](p)
    return ns
def full(p):
    ns = pw_table(p)
    # monkey: copy of run() internals returning out
    code = srcm.replace("    St = {k: out[(k, k)] for k in range(p - 1)}", "    return out\n    St = {k: out[(k, k)] for k in range(p - 1)}")
    ns2 = {}
    exec(code, ns2)
    return ns2['run'](p, None, False)
for p in [5, 7, 11, 13]:
    out = full(p)
    g0 = prim_root(p)
    dlog = {pow(g0, e, p): e for e in range(p - 1)}
    z = np.exp(2j * np.pi / (p - 1))
    globals()['g0'] = g0
    bad = 0; tot = 0
    for (a, b), m in out.items():
        k = (a - b) % (p - 1)           # chi = chi1/chi2 = omega^(a-b)
        eps = 1 if b % 2 == 0 else -1   # chi2(-1) = (-1)^b
        mb = mult(p, k, eps, dlog, z)
        # for a == b the Ind is chi o det + St (x) chi; the 1-dim part has multiplicity 0, so compare directly
        tot += 1
        if mb != m: bad += 1
    print("p=%d: Borel-reduction multiplicity == PW multiplicity for all %d pairs (a<=b): %s (mismatches %d)" % (p, tot, bad == 0, bad))
