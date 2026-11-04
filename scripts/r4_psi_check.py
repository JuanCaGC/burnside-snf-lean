#!/usr/bin/env python3
"""R4: computational check of the CONTENT of Theorem 5.2 of Tschinkel-Yang-Zhang (arXiv:2112.12801 §5) on the
presentation of BC_n(G) that the Lean model uses (relations (C) for all g, (V), (B2) with Theta_2), for small G.

It is independent of Julia's Theorem 5.2 matrices (no column-labelling issue): it takes the model's own symbol
set, builds the paper's maps on symbols
    Psi(H,Y,b) = sum_{H' <= H, H' != 1, b|H' zero-free} (H',Y,b|H')
    Phi(H,Y,b) = sum_{H' <= H, H' != 1, b|H' zero-free} mu(H',H) (H',Y,b|H')      (mu: Moebius fn of Sub(H))
and checks, as integer matrices / lattices (not only cokernels):
  (1) Psi o Phi = Phi o Psi = Id on SC_n(G)                            [paper §5.4]
  (2) Psi(R_BC)  is contained in R_BC'   (R = relation lattice; BC' = relations (C),(V),(B2') = no Theta_2)
  (3) Phi(R_BC') is contained in R_BC
  hence Psi(R_BC) = R_BC' and Psi induces BC_n(G) = SC_n/R_BC  ->  BC'_n(G) = SC_n/R_BC'  an isomorphism.
Also reports whether R_BC = R_BC' as lattices (they are not always equal: C2xS3 n=2).

Reuses scripts/audit_bc_py.py (task C8's independent implementation of the direct definition).
Usage:  python3 -I scripts/r4_psi_check.py [--mutant theta_plus|theta_kerbi] [GROUP:N ...]
        (default: a list of small cases; with --mutant the check must FAIL where Theta_2 matters)
"""
import importlib.util
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("audit_bc_py", HERE / "audit_bc_py.py")
A = importlib.util.module_from_spec(spec)
sys.modules["audit_bc_py"] = A
spec.loader.exec_module(A)


def mobius_sub(H_els, subs_below):
    """Moebius function mu(K, H) of the poset of subgroups K <= H, H abelian (all subgroups of H are in `subs_below`,
    a list of frozensets); returns dict K -> mu(K, H)."""
    order = sorted(subs_below, key=len, reverse=True)  # H first
    H = order[0]
    mu = {H: 1}
    for K in order[1:]:
        # sum_{K <= K' <= H} mu(K', H) = 0   (left recursion; the paper's Phi uses mu(H',H))
        mu[K] = -sum(mu[Kp] for Kp in order if K < Kp)
    return mu


def build(Gname, n):
    G = A.make_group(Gname)
    M = A.Model(G, n)
    N = len(M.symbols)
    # subgroup lookup
    subs = {tuple(sorted(K)): K for K in M.subs}
    psi = [dict() for _ in range(N)]
    phi = [dict() for _ in range(N)]
    for i, (Hs, Y, beta) in enumerate(M.symbols):
        H = frozenset(Hs)
        below = [K for K in M.subs if K <= H]
        mu = mobius_sub(H, below)
        pos = {h: k for k, h in enumerate(Hs)}
        for K in below:
            if len(K) == 1:
                continue
            Ks = tuple(sorted(K))
            restr = tuple(sorted(tuple(b[pos[h]] for h in Ks) for b in beta))
            if not all(any(x) for x in restr):
                continue  # zero in b|H': the symbol is zero by the paper's convention
            t = (Ks, Y, restr)
            j = M.index[t]
            psi[i][j] = psi[i].get(j, 0) + 1
            phi[i][j] = phi[i].get(j, 0) + mu[K]
    return G, M, psi, phi


def matmul_sparse(P, Q, N):
    out = []
    for i in range(N):
        d = {}
        for k, a in P[i].items():
            for j, b in Q[k].items():
                d[j] = d.get(j, 0) + a * b
        out.append({j: v for j, v in d.items() if v})
    return out


def apply_row(row, P):
    """row (dict col->coef) times matrix P (list of dict): the image under the Z-linear map s -> P[s]."""
    d = {}
    for s, c in row.items():
        for j, v in P[s].items():
            d[j] = d.get(j, 0) + c * v
    return {j: v for j, v in d.items() if v}


def basis_of(rows, N):
    B = A.hnf(rows, N)
    piv = {}
    for r in B:
        c = next(k for k, x in enumerate(r) if x)
        piv[c] = r
    return piv


def member(v, piv, N):
    r = [0] * N
    for c, x in v.items():
        r[c] = x
    while True:
        c = next((k for k, x in enumerate(r) if x), None)
        if c is None:
            return True
        if c not in piv or r[c] % piv[c][c] != 0:
            return False
        q = r[c] // piv[c][c]
        r = [x - q * y for x, y in zip(r, piv[c])]


def check(Gname, n, mutant=None):
    t0 = time.time()
    G, M, psi, phi = build(Gname, n)
    N = len(M.symbols)
    I = [{i: 1} for i in range(N)]
    assert matmul_sparse(psi, phi, N) == I, "Psi o Phi != Id"
    assert matmul_sparse(phi, psi, N) == I, "Phi o Psi != Id"
    R = M.rows(theta=True, mutant=mutant)  # mutant: negative control (a deliberately wrong relation)
    Rp = M.rows(theta=False)
    pivR, pivRp = basis_of(R, N), basis_of(Rp, N)
    ok2 = all(member(apply_row(r, psi), pivRp, N) for r in R)
    ok3 = all(member(apply_row(r, phi), pivR, N) for r in Rp)
    same = (sorted(map(tuple, A.hnf(R, N))) == sorted(map(tuple, A.hnf(Rp, N))))
    ctrivial = sum(1 for s in M.symbols if len(s[0]) > 1)  # informational
    psi_id = all(psi[i] == {i: 1} for i in range(N))
    nontriv_psi = sum(1 for i in range(N) if psi[i] != {i: 1})
    print(f"{Gname:>8}{'' if mutant is None else ' [MUTANT ' + mutant + ']'} n={n}: {N:4d} symbols | Psi.Phi=Phi.Psi=Id: yes | Psi(R_BC) in R_BC': {ok2} | "
          f"Phi(R_BC') in R_BC: {ok3} | R_BC == R_BC' as lattices: {same} | "
          f"Psi != id on {nontriv_psi} symbols | {time.time() - t0:.1f}s", flush=True)
    return ok2 and ok3


if __name__ == "__main__":
    mut = None
    if "--mutant" in sys.argv:
        k = sys.argv.index("--mutant")
        mut = sys.argv[k + 1]
        del sys.argv[k:k + 2]
    cases = [a.split(":") for a in sys.argv[1:]] or [
        ["S3", 2], ["S3", 3], ["C3", 2], ["C4", 2], ["D5", 2], ["S4", 2], ["C2xS3", 2],
        ["C2xC2", 2], ["C3xC3", 2], ["C2xC4", 2], ["D4", 2], ["Q8", 2], ["A4", 2], ["C2xC2xC2", 2],
        ["C2xS3", 3], ["C3xC3", 3], ["C2xC4", 3]]
    allok = True
    for g, n in cases:
        allok &= check(g, int(n), mut)
    print("ALL OK" if allok else "SOME FAILED")
    sys.exit(0 if allok else 1)
