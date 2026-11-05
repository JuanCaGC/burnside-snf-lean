#!/usr/bin/env python3
"""R5: B_n(H) for a finite abelian group H = prod Z/m_i (H^vee identified with H), optional automorphism-group quotient.
Same definition as bn.py (operative definition of Lemma 5.1).  usage: babel.py "m1,m2,.." n"""
import sys
from itertools import combinations_with_replacement, product
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bn import coker_invariants, fmt


class Ab:
    def __init__(self, mods):
        self.mods = list(mods)
        self.elems = list(product(*[range(m) for m in self.mods]))
        self.index = {e: i for i, e in enumerate(self.elems)}
        self.N = len(self.elems)
        self.add = [[self.index[tuple((a + b) % m for a, b, m in zip(x, y, self.mods))] for y in self.elems] for x in self.elems]
        self.neg = [self.index[tuple((-a) % m for a, m in zip(x, self.mods))] for x in self.elems]
        self.zero = self.index[tuple(0 for _ in self.mods)]

    def sub(self, i, j):
        return self.add[i][self.neg[j]]

    def generated(self, S):
        sub = {self.zero}
        todo = [self.zero]
        S = [s for s in S if s != self.zero]
        while todo:
            x = todo.pop()
            for s in S:
                y = self.add[x][s]
                if y not in sub:
                    sub.add(y)
                    todo.append(y)
        return len(sub)


def B(mods, n, autos=()):
    """autos: list of automorphisms given as permutations (lists) of element indices (acting on characters)."""
    H = Ab(mods)
    def canon(t):
        best = tuple(sorted(t))
        for a in autos:
            c = tuple(sorted(a[x] for x in t))
            if c < best:
                best = c
        return best
    idx = {}
    for t in combinations_with_replacement(range(H.N), n):
        if H.generated(t) != H.N:
            continue
        c = canon(t)
        if c not in idx:
            idx[c] = len(idx)
    rows = set()
    for t in list(idx):
        for i in range(n):
            for j in range(i + 1, n):
                bi, bj = t[i], t[j]
                if bi == H.zero or bj == H.zero:
                    continue
                rest = [t[k] for k in range(n) if k != i and k != j]
                if bi == bj:
                    c = canon(tuple(sorted(rest + [H.zero, bi])))
                    r = {idx[t]: 1}
                    r[idx[c]] = r.get(idx[c], 0) - 1
                    rows.add(tuple(sorted((k, v) for k, v in r.items() if v)))
                if H.add[bi][bj] == H.zero:
                    rows.add(((idx[t], 1),))
                if bi != bj:
                    r = {idx[t]: 1}
                    for new in (rest + [H.sub(bi, bj), bj], rest + [bi, H.sub(bj, bi)]):
                        c = canon(tuple(sorted(new)))
                        r[idx[c]] = r.get(idx[c], 0) - 1
                    rows.add(tuple(sorted((k, v) for k, v in r.items() if v)))
    return coker_invariants(len(idx), [dict(r) for r in rows if r])


if __name__ == "__main__":
    mods = [int(x) for x in sys.argv[1].split(",")]
    for n in range(1, int(sys.argv[2]) + 1):
        print("B_%d(%s) = %s" % (n, "x".join("Z/%d" % m for m in mods), fmt(B(mods, n))))
