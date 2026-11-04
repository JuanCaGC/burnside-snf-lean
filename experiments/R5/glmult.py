#!/usr/bin/env python3
"""R5: multiplicities of the irreducible constituents of B_2(F_p^2) (x) C as a GL_2(F_p)-module, via the Peter-Weyl reduction
(PROVED in the report):   mult(pi) = dim pi - rank [ pi(w)-1 | pi(A)+pi(B)-1 ]   with
   w=[[0,1],[1,0]], A=[[1,-1],[0,1]], B=[[1,0],[-1,1]].
Models: principal series Ind(chi1,chi2) = {f: F_p^2\\0 -> C, f(tx)=chi1(t)f(x)},  (pi(g)f)(x)=chi2(det g)^{-1} f(xg)  (dim p+1; this is Ind(chi1/chi2, chi2^{-1}), relabelled in the code).
Cuspidals are not constructed: their total multiplicity is obtained from  dim V = p*(#St) + (p+1)*(#PS) + (p-1)*(#cusp)  with dim V from the exact formula/computation.
usage: glmult.py p [p ...]"""
import sys
import numpy as np

def prim_root(p):
    for g in range(2, p):
        if len({pow(g, e, p) for e in range(p - 1)}) == p - 1: return g

def run(p, dimV=None, verbose=True):
    g0 = prim_root(p)
    dlog = {pow(g0, e, p): e for e in range(p - 1)}
    z = np.exp(2j * np.pi / (p - 1))
    chi = lambda k, t: z ** (k * dlog[t % p])          # omega^k(t)
    reps = [(1, t) for t in range(p)] + [(0, 1)]          # one vector per line
    def normalize(x):
        x0, x1 = x
        if x0 % p: s = x0 % p; return reps[(x1 * pow(s, -1, p)) % p], s
        s = x1 % p; return (0, 1), s                       # x = s * rep
    idx = {r: i for i, r in enumerate(reps)}
    def mat_inv(g):
        a, b, c, d = g[0][0], g[0][1], g[1][0], g[1][1]
        det = (a * d - b * c) % p; di = pow(det, -1, p)
        return [[d * di % p, (-b) * di % p], [(-c) * di % p, a * di % p]], det
    def pi_matrix(k1, k2, g):
        gi, det = mat_inv(g)
        P = np.zeros((p + 1, p + 1), dtype=complex)
        for r in reps:
            x = (sum(r[k] * gi[k][0] for k in range(2)) % p, sum(r[k] * gi[k][1] for k in range(2)) % p)   # rep * g^{-1}
            rp, s = normalize(x)                                                                           # = s * rp
            P[idx[rp], idx[r]] = chi(k2, det) ** -1 * chi(k1, s) ** -1
        return P
    W = [[0, 1], [1, 0]]; A = [[1, p - 1], [0, 1]]; Bm = [[1, 0], [p - 1, 1]]
    out = {}
    # NOTE: the model {f homogeneous of degree k1} (x) det^{-k2} is Ind_B^G(omega^(k1-k2), omega^(-k2)); so to get Ind(omega^a, omega^b) use k1=a-b, k2=-b.
    for a in range(p - 1):
        for b in range(a, p - 1):
            k1, k2 = (a - b) % (p - 1), (-b) % (p - 1)
            Pw, Pa, Pb = (pi_matrix(k1, k2, g) for g in (W, A, Bm))
            I = np.eye(p + 1)
            M = np.hstack([Pw - I, Pa + Pb - I])
            m = (p + 1) - np.linalg.matrix_rank(M, tol=1e-8)
            out[(a, b)] = m
    # chi1==chi2: Ind = chi o det (+) St (x) chi ; the 1-dim piece has multiplicity 0 (shown in the report), so m is the St multiplicity
    St = {k: out[(k, k)] for k in range(p - 1)}
    PS = {kk: m for kk, m in out.items() if kk[0] != kk[1] and m}
    nSt = sum(St.values()); nPS = sum(PS.values())
    res = {"St_even": sum(m for k, m in St.items() if k % 2 == 0), "St_odd": sum(m for k, m in St.items() if k % 2 == 1),
           "PS_mult_total": nPS, "PS_distinct": len(PS), "PS_mult_hist": {m: list(PS.values()).count(m) for m in sorted(set(PS.values()))}}
    if dimV is not None:
        rest = dimV - p * nSt - (p + 1) * nPS
        res["cusp_total"] = rest / (p - 1)
    if verbose:
        print("p=%d: St(x)omega^k: even k mult %d (distinct %d), odd k mult %d (distinct %d) | principal series: distinct %d, mult histogram %s%s" % (
            p, res["St_even"], sum(1 for k, m in St.items() if k % 2 == 0 and m), res["St_odd"], sum(1 for k, m in St.items() if k % 2 == 1 and m),
            res["PS_distinct"], res["PS_mult_hist"], "" if dimV is None else " | cuspidal constituents (with mult): %s" % res["cusp_total"]))
        print("      St multiplicities by k: %s" % {k: m for k, m in St.items() if m})
    return res

def dimV_formula(p): return (p - 1) * (p ** 3 + 6 * p ** 2 - p + 6) // 24

if __name__ == "__main__":
    for p in [int(a) for a in sys.argv[1:]]:
        run(p, dimV_formula(p) if p >= 3 else None)
