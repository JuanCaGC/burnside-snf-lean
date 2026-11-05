"""R8 item 3: exact character check of  B_3(F_3^3) (x) Q  as a GL_3(F_3)-module (R5 claimed:  (St (x) sgn o det) + pi_39, both irreducible).

Everything from group data:  chi_M(g) = trace of g on M (x) F_l (l = 137 > 2*66, symmetric lift: B_3(F_3^3) is torsion-free of rank 66 by the Smith
form of bn.py/R5 -- the dimension 66 is re-measured here), the Steinberg character by the alternating sum of permutation characters
St = 1_B^G - 1_{P1}^G - 1_{P2}^G + 1_G (Solomon-Tits; READ from memory, dimension 27 is checked), norms by exact Fractions.
"""
import itertools
import sys
from fractions import Fraction

from . import bn as bnmod, modules
from .brauer import sym_lift, trace_on_quotient


def conj_classes(p, r, gens):
    els = [tuple(tuple(row) for row in zip(*([iter(t)] * r))) for t in itertools.product(range(p), repeat=r * r)]
    G = [g for g in els if bnmod.rank_mod_p(list(g), p, r) == r]
    inv = {g: bnmod.mat_inv(g, p) for g in G}
    seen, classes = set(), []
    for g in G:
        if g in seen:
            continue
        orbit, todo = {g}, [g]
        while todo:
            x = todo.pop()
            for s in gens:
                y = bnmod.mat_mul(bnmod.mat_mul(s, x, p), inv[s], p)
                if y not in orbit:
                    orbit.add(y)
                    todo.append(y)
        seen |= orbit
        classes.append((g, len(orbit)))
    assert sum(sz for _, sz in classes) == len(G)
    return G, classes


def subspaces(p, r, k):
    """all k-dimensional subspaces of F_p^r as frozensets of vectors."""
    vecs = list(itertools.product(range(p), repeat=r))
    out = set()
    for basis in itertools.combinations(vecs, k):
        if bnmod.rank_mod_p(list(basis), p, r) < k:
            continue
        span = frozenset(tuple(sum(c * b[i] for c, b in zip(cs, basis)) % p for i in range(r))
                         for cs in itertools.product(range(p), repeat=k))
        out.add(span)
    return list(out)


def act(g, v, p):
    return tuple(sum(g[i][k] * v[k] for k in range(len(v))) % p for i in range(len(v)))


def steinberg_char(p, classes):
    pts, lns = subspaces(p, 3, 1), subspaces(p, 3, 2)
    flags = [(P, L) for P in pts for L in lns if P <= L]
    vals = []
    for g, _ in classes:
        fp = sum(1 for P in pts if frozenset(act(g, v, p) for v in P) == P)
        fl = sum(1 for L in lns if frozenset(act(g, v, p) for v in L) == L)
        ff = sum(1 for P, L in flags if frozenset(act(g, v, p) for v in P) == P and frozenset(act(g, v, p) for v in L) == L)
        vals.append(ff - fp - fl + 1)
    return vals


def det3(g, p):
    return (g[0][0] * (g[1][1] * g[2][2] - g[1][2] * g[2][1]) - g[0][1] * (g[1][0] * g[2][2] - g[1][2] * g[2][0])
            + g[0][2] * (g[1][0] * g[2][1] - g[1][1] * g[2][0])) % p


def main(p=3, l=137):
    r = 3
    gens = bnmod.standard_generators(p, r)
    G, classes = conj_classes(p, r, gens)
    bn = bnmod.BN(p, r, r)
    Q = modules.QuotientModule(bn, l)
    chi = [sym_lift(trace_on_quotient(Q, bn.symbol_perm(g)), l) for g, _ in classes]
    st = steinberg_char(p, classes)
    sgn = [1 if det3(g, p) == 1 else -1 for g, _ in classes]
    order = len(G)

    def ip(f, h):
        return Fraction(sum(sz * a * b for (_, sz), a, b in zip(classes, f, h)), order)

    stw = [a * b for a, b in zip(st, sgn)]
    res = dict(order=order, classes=len(classes), dim=Q.d, chi1=chi[[i for i, (g, _) in enumerate(classes) if g == bnmod.identity(r)][0]],
               St_deg=st[[i for i, (g, _) in enumerate(classes) if g == bnmod.identity(r)][0]],
               norm_chi=ip(chi, chi), norm_St=ip(st, st), mult_St_sgn=ip(chi, stw), mult_St_triv_twist=ip(chi, st))
    rest = [a - b for a, b in zip(chi, stw)]
    res["norm_rest"] = ip(rest, rest)
    res["deg_rest"] = rest[[i for i, (g, _) in enumerate(classes) if g == bnmod.identity(r)][0]]
    return res


if __name__ == "__main__":
    for k, v in main().items():
        print(k, v)
