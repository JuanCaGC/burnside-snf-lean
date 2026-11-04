"""Evidence table for the research questions of the report (all COMPUTED, untrusted exploration).
For each (p, r, n):  Z-structure of B_n(F_p^r), d = dim_{F_p} B/pB, whether p^{r(r-1)/2} | d (necessary for projectivity of
B/pB over F_p[GL_r(F_p)]), and the number of free summands of B/pB restricted to the Sylow p-subgroup U of upper
unitriangular matrices:  #free summands = rank of the norm element sum_{x in U} rho_x  (M free over F_p[U]  iff  |U| * rank = d)."""
import sys
from collections import Counter

from . import bn as bnmod, fplin, modules
from .intlin import cokernel, describe
from .tests.test_validate_bn import primary


def unitriangular_all(p, r):
    import itertools
    pos = [(i, j) for i in range(r) for j in range(i + 1, r)]
    for vals in itertools.product(range(p), repeat=len(pos)):
        m = [[1 if i == j else 0 for j in range(r)] for i in range(r)]
        for (i, j), v in zip(pos, vals):
            m[i][j] = v
        yield tuple(tuple(x) for x in m)


def row(p, r, n):
    bn = bnmod.BN(p, r, n)
    if bn.N == 0:
        return dict(p=p, r=r, n=n, N=0, M="0", d=0)
    free, tors = cokernel(bn.relation_rows(), bn.N)
    Q = modules.QuotientModule(bn, p)
    d = Q.d
    Npos = r * (r - 1) // 2
    U = list(unitriangular_all(p, r))
    res = dict(p=p, r=r, n=n, N=bn.N, M=describe(free, tors), d=d, divisible=(d % p ** Npos == 0) if d else True)
    if d:
        tot = fplin.zeros(d, d)
        for x in U:
            tot = fplin.mat_add(tot, Q.rho(x), p)
        rk = fplin.rank(tot, p)
        res["U_free_summands"] = rk
        res["U_free"] = (rk * len(U) == d)
    return res


if __name__ == "__main__":
    cases = [(2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 4, 4),
             (3, 2, 2), (3, 2, 3), (3, 2, 4), (3, 3, 3), (5, 2, 2), (5, 2, 3), (7, 2, 2)]
    for c in cases:
        try:
            print(row(*c), flush=True)
        except Exception as e:                                 # noqa: BLE001
            print(c, "ERR", type(e).__name__, e, flush=True)
