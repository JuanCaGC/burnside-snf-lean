#!/usr/bin/env python3
"""R5: mult of Ind_B^G(chi1,chi2) (irreducible when chi1!=chi2; = St(x)chi when chi1=chi2) in B_2(F_p^2)(x)C via the Borel/unipotent reduction:
   Phi : F_p^2\\0 -> C with  Phi(l x)=chi(l)Phi(x) (chi=chi1/chi2),  Phi(x2,x1)=eps*Phi(x1,x2) (eps=chi2(-1)),  and
   Phi(x1,x2)=Phi(x1-x2,x2)+Phi(x1,x2-x1) for all x != 0.   [derivation in the report; to be checked against exact computations]
usage: borel_reduction.py p"""
import sys
import numpy as np

def prim_root(p):
    for g in range(2, p):
        if len({pow(g, e, p) for e in range(p - 1)}) == p - 1: return g

def mult(p, k, eps, dlog, z):
    pts = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0)]
    idx = {x: i for i, x in enumerate(pts)}
    rows = []
    n = len(pts)
    def chi(l): return z ** (k * dlog[l % p])
    for x in pts:                          # homogeneity: Phi(l x) = chi(l) Phi(x) for l = generator, enough
        for l in [g0]:
            r = np.zeros(n, dtype=complex); r[idx[((l * x[0]) % p, (l * x[1]) % p)]] += 1; r[idx[x]] -= chi(l); rows.append(r)
        a, b = x                           # swap
        r = np.zeros(n, dtype=complex); r[idx[(b, a)]] += 1; r[idx[x]] -= eps; rows.append(r)
        r = np.zeros(n, dtype=complex)     # 3-term relation
        r[idx[x]] += 1
        r[idx[(a - b) % p, b]] -= 1 if ((a - b) % p, b) != (0, 0) else 0
        r[idx[(a, (b - a) % p)]] -= 1 if (a, (b - a) % p) != (0, 0) else 0
        rows.append(r)
    M = np.array(rows)
    return n - np.linalg.matrix_rank(M, tol=1e-8)

p = int(sys.argv[1])
g0 = prim_root(p)
dlog = {pow(g0, e, p): e for e in range(p - 1)}
z = np.exp(2j * np.pi / (p - 1))
print("p=%d: dim of the (chi=omega^k, swap sign eps) solution space of the reduced system" % p)
for k in range(p - 1):
    print("  k=%d : eps=+1 -> %d ; eps=-1 -> %d" % (k, mult(p, k, 1, dlog, z), mult(p, k, -1, dlog, z)))
