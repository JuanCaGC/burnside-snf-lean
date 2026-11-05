#!/usr/bin/env python3
"""R4: brute-force check of Lemma 2.1 and Corollary 2.2 of Tschinkel-Yang-Zhang (arXiv:2112.12801 §2)
on small finite abelian groups  Z/n1 x Z/n2 (x Z/n3).  Standard library only.

Lemma 2.1: for H'' <= H' < G:  sum_{H <= G, H ∩ H' = H''} mu(H, G) = 0.
Cor. 2.2 : for H'' <= H ∩ H':  sum_{Ht <= H, Ht' <= H', Ht ∩ Ht' = H''} mu(Ht,H) mu(Ht',H')
           = mu(H'',H) if H = H' else 0.
mu is the Moebius function of the subgroup lattice of G (recursive definition, paper (2.1)).

Usage: python3 -I scripts/r4_check_mobius.py
"""
import itertools
import sys
from functools import lru_cache


def make_group(orders):
    elems = list(itertools.product(*[range(o) for o in orders]))

    def add(a, b):
        return tuple((x + y) % o for x, y, o in zip(a, b, orders))

    zero = tuple(0 for _ in orders)
    return elems, add, zero


def subgroups(orders):
    elems, add, zero = make_group(orders)

    def closure(gens):
        S = {zero}
        frontier = [zero]
        while frontier:
            x = frontier.pop()
            for g in gens:
                y = add(x, g)
                if y not in S:
                    S.add(y)
                    frontier.append(y)
        return frozenset(S)

    subs = {frozenset([zero])}
    changed = True
    while changed:  # close under "add one element"
        changed = False
        for H in list(subs):
            for e in elems:
                if e not in H:
                    K = closure(list(H) + [e])
                    if K not in subs:
                        subs.add(K)
                        changed = True
    return sorted(subs, key=lambda s: (len(s), sorted(s))), closure


def mobius(subs):
    mu = {}
    order = sorted(subs, key=len)
    for H in order:
        below = [K for K in order if K <= H]
        for Hpp in sorted(below, key=len, reverse=True):
            if Hpp == H:
                mu[(Hpp, H)] = 1
            else:
                mu[(Hpp, H)] = -sum(mu[(Hpp, K)] for K in below if Hpp <= K < H)
    return mu


def check(orders):
    subs, _ = subgroups(orders)
    mu = mobius(subs)
    G = max(subs, key=len)
    n21 = 0
    for Hp in subs:
        if Hp == G:
            continue
        for Hpp in subs:
            if not Hpp <= Hp:
                continue
            s = sum(mu[(H, G)] for H in subs if (H & Hp) == Hpp)
            assert s == 0, ("Lemma 2.1 fails", orders, Hpp, Hp, s)
            n21 += 1
    n22 = 0
    for H in subs:
        for Hq in subs:
            for Hpp in subs:
                if not Hpp <= (H & Hq):
                    continue
                s = sum(mu[(Ht, H)] * mu[(Htq, Hq)]
                        for Ht in subs if Ht <= H
                        for Htq in subs if Htq <= Hq and (Ht & Htq) == Hpp)
                want = mu[(Hpp, H)] if H == Hq else 0
                assert s == want, ("Cor 2.2 fails", orders, H, Hq, Hpp, s, want)
                n22 += 1
    # Moebius inversion Phi o Psi = id on the lattice (sanity of the recursive definition)
    for H in subs:
        for Hpp in subs:
            if Hpp <= H:
                assert sum(mu[(Hpp, K)] for K in subs if Hpp <= K <= H) == (1 if Hpp == H else 0)
    print(f"{'x'.join('Z%d' % o for o in orders):>12}: {len(subs):3d} subgroups, "
          f"Lemma 2.1: {n21} cases OK, Cor 2.2: {n22} cases OK, mu(1,G) = {mu[(min(subs, key=len), G)]}")


if __name__ == "__main__":
    for o in [(6,), (4,), (2, 2), (3, 3), (2, 4), (2, 6), (4, 4), (2, 2, 2), (3, 3, 3), (9,), (2, 2, 3)]:
        check(o)
    print("all checks passed")
