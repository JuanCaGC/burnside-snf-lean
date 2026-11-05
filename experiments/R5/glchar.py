#!/usr/bin/env python3
"""R5: character of GL_n(F_p) on B_n(F_p^n) (x) Q, computed independently of the Julia code.
B_n(F_p^n) = Z[unordered bases]/(blow-up relations).  V = Hom(B,F_l) = solutions phi of the relations on functions on unordered bases;
GL_n acts by (g phi)(x) = phi(x g) (x = matrix whose rows are the characters).  Basis of V from RREF: free columns F with Phi[:,F]=I, so
chi(g) = sum_i Phi[i, idx(x_i g)].  Then <chi,chi>, <chi,1>, <chi,det^k> by summing over all of GL_n(F_p).
usage: glchar.py p n"""
import sys, itertools
import numpy as np

L = 1000003  # prime modulus for the nullspace computation (torsion-free cokernel => rank mod L equals rank over Q; checked against exact values)

def det_mod(M, p):
    n = len(M)
    M = [list(r) for r in M]
    d = 1
    for c in range(n):
        piv = None
        for r in range(c, n):
            if M[r][c] % p: piv = r; break
        if piv is None: return 0
        if piv != c: M[c], M[piv] = M[piv], M[c]; d = -d
        d = d * M[c][c] % p
        inv = pow(M[c][c], -1, p)
        for r in range(c + 1, n):
            f = M[r][c] * inv % p
            if f: M[r] = [(a - f * b) % p for a, b in zip(M[r], M[c])]
    return d % p

def matmul_rows(rows, g, p):
    n = len(g)
    return tuple(tuple(sum(r[k] * g[k][j] for k in range(n)) % p for j in range(n)) for r in rows)

def compute(p, n):
    vecs = list(itertools.product(range(p), repeat=n))
    GL = []
    for rows in itertools.product(vecs, repeat=n):
        if det_mod(rows, p): GL.append(rows)
    order = len(GL)
    canon = lambda rows: tuple(sorted(rows))
    X = {}
    for g in GL:
        c = canon(g)
        if c not in X: X[c] = len(X)
    Xl = list(X)
    N = len(X)
    rels = set()
    for x in Xl:
        for i in range(n):
            for j in range(i + 1, n):
                bi, bj = x[i], x[j]
                r1 = list(x); r1[i] = tuple((a - b) % p for a, b in zip(bi, bj))
                r2 = list(x); r2[j] = tuple((b - a) % p for a, b in zip(bi, bj))
                row = {}
                for c, v in ((canon(x), 1), (canon(r1), -1), (canon(r2), -1)):
                    row[X[c]] = row.get(X[c], 0) + v
                rels.add(tuple(sorted((k, v) for k, v in row.items() if v)))
    M = np.zeros((len(rels), N), dtype=np.int64)
    for ri, r in enumerate(rels):
        for k, v in r: M[ri, k] = v % L
    # RREF mod L
    M %= L
    piv_cols = []
    r0 = 0
    for c in range(N):
        nz = np.nonzero(M[r0:, c])[0]
        if len(nz) == 0: continue
        pr = r0 + nz[0]
        if pr != r0: M[[r0, pr]] = M[[pr, r0]]
        M[r0] = (M[r0] * pow(int(M[r0, c]), -1, L)) % L
        col = M[:, c].copy(); col[r0] = 0
        idx = np.nonzero(col)[0]
        if len(idx): M[idx] = (M[idx] - np.outer(col[idx], M[r0])) % L
        piv_cols.append(c); r0 += 1
        if r0 == M.shape[0]: break
    rank = len(piv_cols)
    free = [c for c in range(N) if c not in set(piv_cols)]
    d = len(free)
    # nullspace basis: for free column f: phi_f(f)=1, phi_f(piv_k) = -M[k,f]
    Phi = np.zeros((d, N), dtype=np.int64)
    for a, f in enumerate(free):
        Phi[a, f] = 1
        for k, c in enumerate(piv_cols):
            Phi[a, c] = (-M[k, f]) % L
    xs = [Xl[f] for f in free]
    chi = []
    for g in GL:
        t = 0
        for a, x in enumerate(xs):
            t += int(Phi[a, X[canon(matmul_rows(x, g, p))]])
        t %= L
        if t > L // 2: t -= L
        chi.append(t)
    chi = np.array(chi, dtype=np.int64)
    return GL, chi, N, d

def report(p, n, GL, chi, N, d):
    order = len(GL)
    dets = np.array([det_mod(g, p) for g in GL])
    # primitive root
    gen = next(a for a in range(2, p + 1) if len({pow(a, e, p) for e in range(p - 1)}) == p - 1) if p > 2 else 1
    dlog = {pow(gen, e, p): e for e in range(p - 1)} if p > 2 else {1: 0}
    print("p=%d n=%d |GL|=%d #bases=%d  dim V (=rank B_n(F_p^n)) = %d" % (p, n, order, N, d))
    print("  <chi,chi> = %s   (sum of squared multiplicities)" % (np.sum(chi * chi) / order))
    print("  <chi,1>   = %s" % (np.sum(chi) / order))
    for k in range(1, p - 1):
        w = np.array([np.cos(2 * np.pi * k * dlog[int(dd)] / (p - 1)) for dd in dets])
        print("  <chi,(omega^%d o det)> = %.6f" % (k, np.sum(chi * w) / order))
    # character on center scalar -I and on identity
    print("  chi(1) = %d ; chi values on scalar matrices:" % chi[[i for i, g in enumerate(GL) if all(g[i2][j] == (1 if i2 == j else 0) for i2 in range(n) for j in range(n))][0]],
          sorted({int(chi[i]) for i, g in enumerate(GL) if all(g[a][b] == (g[0][0] if a == b else 0) for a in range(n) for b in range(n))}))

def main(p, n):
    GL, chi, N, d = compute(p, n)
    report(p, n, GL, chi, N, d)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
