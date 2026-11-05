"""R8: which composition factor of M (x) F_p is the Steinberg module (x) det^j ?   (GL_r(F_p), defining characteristic, any r small)
usage: python3 -m scripts.modcert.identify_st P R N     e.g. 3 3 3  -> chain of cert B (same seed as export_lean), then explicit
intertwiners  Phi X_k = sigma_k^{(j)} Phi  between each factor of dimension p^{r(r-1)/2} and  St (x) det^j  (St from its definition, steinberg.py)."""
import random
import sys

from . import bn as bnmod, cert_b, cert_st, fplin, modules, produce, steinberg
from .identify import find_iso


def main(p, r, n, seed=20261104):
    l = p
    gens = bnmod.standard_generators(p, r)
    cb = cert_b.build(p, r, n, l, gens, random.Random(seed))
    Q = modules.QuotientModule(bnmod.BN(p, r, n), l)
    blocks = produce.diagonal_blocks([Q.rho(g) for g in gens], cb["T"], cb["sizes"], cb["d"], l)
    St = steinberg.SteinbergModule(p, r, l, gens)
    out = []
    for j, s in enumerate(cb["sizes"]):
        hit = None
        if s == St.d:
            for tw in range(p - 1):
                Ys = cert_st.twisted(St, gens, p, l, tw)
                if find_iso(blocks[j], Ys, s, l) is not None:
                    hit = tw
        out.append((s, hit))
    return cb["sizes"], out


if __name__ == "__main__":
    p, r, n = map(int, sys.argv[1:4])
    sizes, out = main(p, r, n)
    print("sizes", sizes)
    print("Steinberg-sized factors: (dim, det-twist j such that factor = St (x) det^j)", [o for o in out if o[1] is not None or o[0] == p ** (r * (r - 1) // 2)])
