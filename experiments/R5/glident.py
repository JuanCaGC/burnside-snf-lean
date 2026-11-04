#!/usr/bin/env python3
"""R5: identify constituents of the GL_n(F_p)-module B_n(F_p^n)(x)C using (a) the Steinberg character twisted by omega^k o det,
(b) Frobenius reciprocity with principal series Ind_B^G(lambda), lambda=(omega^{a_1},...,omega^{a_n}) (Borel = upper triangular).  usage: glident.py p n"""
import sys, itertools
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from glchar import compute, det_mod, matmul_rows

def subspaces_fixed(g, p, n):
    """number of fixed complete flags / fixed subspaces of each dim, for row-vector action x -> x g."""
    vecs = [v for v in itertools.product(range(p), repeat=n) if any(v)]
    def span(vs):
        S = {tuple([0] * n)}
        for v in vs:
            S = {tuple((a + c * b) % p for a, b in zip(s, v)) for s in S for c in range(p)}
        return frozenset(S)
    subs = {0: {frozenset({tuple([0] * n)})}}
    allsubs = {span([v]) for v in vecs}
    cur = {1: allsubs}
    for k in range(2, n):
        nxt = set()
        for S in cur[k - 1]:
            for v in vecs:
                if tuple(v) not in S: nxt.add(span(list(S) + [v]) if False else frozenset(
                    tuple((a + c * b) % p for a, b in zip(s, v)) for s in S for c in range(p)))
        cur[k] = nxt
    return cur

def main(p, n):
    GL, chi, N, d = compute(p, n)
    order = len(GL)
    gen = next(a for a in range(2, p + 1) if len({pow(a, e, p) for e in range(p - 1)}) == p - 1)
    dlog = {pow(gen, e, p): e for e in range(p - 1)}
    # all subspaces by dimension (as frozensets of vectors)
    vecs = [v for v in itertools.product(range(p), repeat=n) if any(v)]
    def addspan(S, v):
        return frozenset(tuple((a + c * b) % p for a, b in zip(s, v)) for s in S for c in range(p))
    zero = frozenset({tuple([0] * n)})
    levels = {0: {zero}}
    for k in range(1, n):
        levels[k] = {addspan(S, v) for S in levels[k - 1] for v in vecs if v not in S}
    # flags: chains S_1 < S_2 < ... < S_{n-1}
    flags = [[S] for S in levels[1]]
    for k in range(2, n):
        flags = [f + [T] for f in flags for T in levels[k] if f[-1] < T]
    def act(S, g):
        return frozenset(tuple(sum(v[k] * g[k][j] for k in range(n)) % p for j in range(n)) for v in S)
    # St(g) = sum_{J subset of simple roots} (-1)^{|J|} #fixed partial flags of type J  (alternating sum of permutation characters of parabolics)
    types = [t for r in range(0, n) for t in itertools.combinations(range(1, n), r)]  # subset of dims kept
    def fixed_count(g, dims):
        # number of fixed chains with subspace dims `dims`
        if not dims: return 1
        chains = [[S] for S in levels[dims[0]]]
        for k in dims[1:]:
            chains = [c + [T] for c in chains for T in levels[k] if c[-1] < T]
        return sum(1 for c in chains if all(act(S, g) == S for S in c))
    St = []
    for g in GL:
        tot = 0
        for t in types:
            tot += (-1) ** (n - 1 - len(t)) * fixed_count(g, list(t))
        St.append(tot)
    St = np.array(St)
    dets = np.array([det_mod(g, p) for g in GL])
    print("p=%d n=%d dim V=%d  <chi,chi>=%.3f  St(1)=%d  <St,St>=%.3f" % (p, n, d, np.sum(chi * chi) / order, St[0], np.sum(St * St) / order))
    for k in range(p - 1):
        w = np.array([np.cos(2 * np.pi * k * dlog[int(dd)] / (p - 1)) for dd in dets])
        m = np.sum(chi * St * w) / order
        print("   multiplicity of St (x) omega^%d(det) in V: %.4f" % (k, m))
    # Frobenius reciprocity with principal series
    Bidx = [i for i, g in enumerate(GL) if all(g[a][b] == 0 for a in range(n) for b in range(a))]  # upper triangular (g[a][b]=0 for b<a)
    print("   |B| = %d" % len(Bidx))
    seen = set()
    for lam in itertools.product(range(p - 1), repeat=n):
        key = tuple(sorted(lam))
        if key in seen: continue
        seen.add(key)
        s = 0.0
        for i in Bidx:
            g = GL[i]
            ph = sum(lam[a] * dlog[g[a][a]] for a in range(n)) * 2 * np.pi / (p - 1)
            s += chi[i] * np.cos(ph)
        print("   <V, Ind_B^G(omega^%s)> = %.4f   (Ind has dim %d)" % (key, s / len(Bidx), order // len(Bidx)))

main(int(sys.argv[1]), int(sys.argv[2]))
