"""PROVE M (x) F_l is not isomorphic to St by a trace: isomorphic modules have equal traces tr(rho_g) in F_l for every g.
usage: python3 -m scripts.modcert.trace_distinguish P R N L"""
import random
import sys

from . import bn as bnmod, cert_st, fplin, modules, steinberg


def main(p, r, n, l, words=40, seed=1):
    gens = bnmod.standard_generators(p, r)
    Q = modules.QuotientModule(bnmod.BN(p, r, n), l)
    M = [Q.rho(g) for g in gens]
    St = steinberg.SteinbergModule(p, r, l, gens)
    rng = random.Random(seed)
    found = []
    for _ in range(words):
        w = [rng.randrange(len(gens)) for _ in range(rng.randint(1, 7))]
        g, mm, ss = bnmod.identity(r), fplin.identity(Q.d), fplin.identity(Q.d)
        for i in w:
            g = bnmod.mat_mul(g, gens[i], p)
            mm = fplin.mat_mul(mm, M[i], l)
            ss = fplin.mat_mul(ss, St.sigma[i], l)
        tm = sum(mm[i][i] for i in range(Q.d)) % l
        ts = sum(ss[i][i] for i in range(Q.d)) % l
        found.append((cert_st.det_mod(g, p), tm, ts))
    dets = sorted({d for d, _, _ in found})
    diff = [(d, tm, ts) for d, tm, ts in found if tm != ts]
    twisted_ok = all(tm == (pow(d, 1, l) * ts) % l for d, tm, ts in found)
    print(f"(p,r,n,l)=({p},{r},{n},{l}) sampled {len(found)} group elements: dets seen {dets};",
          f"{len(diff)} with tr_M != tr_St;", f"tr_M == det*tr_St on every sample: {twisted_ok}")
    if diff:
        print("example (det, tr_M, tr_St):", diff[0], "=> M is NOT isomorphic to St (traces are isomorphism invariants)")


if __name__ == "__main__":
    main(*map(int, sys.argv[1:5]))
