"""R8 (T9, ordinary side): identify the composition factors of M (x) F_l  (l not dividing |GL_2(F_p)|, l = 1 mod p-1) with principal series
models by explicit intertwiners.   UNTRUSTED producer.

Models over F_l (column convention, homomorphisms):  Ind(m1,m2) = Ind_B^G(chi_{m1} (x) chi_{m2}), B = upper triangular, basis f_x (x in P^1(F_p),
x = G e_1 line); g f_x = psi(b) f_{gx} with  g s_x = s_{gx} b,  b = s_{gx}^{-1} g s_x in B,  psi(b) = chi_{m1}(b11) chi_{m2}(b22),
chi_m(w^k) = omega^{mk} (w a generator of F_p^*, omega of order p-1 in F_l^*).
 * a factor of dimension p+1 is identified by an ISOMORPHISM with Ind(m1,m2) (m1 != m2: irreducible, Ind(m1,m2) = Ind(m2,m1));
 * a factor of dimension p is identified by an INJECTIVE intertwiner into Ind(m,m) = nu_m o det + St (x) nu_m (so it is St (x) nu_m).
"""
import random

from . import bn as bnmod, cert_b, fplin, modules, produce
from .identify import find_iso


def fp_generator(p):
    return next(w for w in range(2, p) if len({pow(w, k, p) for k in range(p - 1)}) == p - 1) if p > 2 else 1


def omega(p, l):
    """element of order p-1 in F_l^*."""
    assert (l - 1) % (p - 1) == 0
    for g in range(2, l):
        w = pow(g, (l - 1) // (p - 1), l)
        if len({pow(w, k, l) for k in range(p - 1)}) == p - 1:
            return w


def points(p):
    return [(1, t) for t in range(p)] + [(0, 1)]


def normalize(v, p):
    if v[0] % p:
        iv = pow(v[0], -1, p)
        return ((v[0] * iv) % p, (v[1] * iv) % p)
    return (0, 1)


def ind_matrix(g, m1, m2, p, l):
    w, om = fp_generator(p), omega(p, l)
    lg = {pow(w, k, p): k for k in range(p - 1)}
    chi = lambda m, x: pow(om, (m * lg[x % p]) % (p - 1), l)
    pts = points(p)
    idx = {x: i for i, x in enumerate(pts)}
    # section s_x : first column = x, second column completes to a basis
    def s(x):
        for t in range(p):
            for u in range(p):
                if (x[0] * u - x[1] * t) % p:
                    return ((x[0], t), (x[1], u))
    M = [[0] * len(pts) for _ in pts]
    for x in pts:
        gx = normalize((g[0][0] * x[0] + g[0][1] * x[1], g[1][0] * x[0] + g[1][1] * x[1]), p)
        b = bnmod.mat_mul(bnmod.mat_mul(bnmod.mat_inv(s(gx), p), g, p), s(x), p)
        assert b[1][0] == 0
        M[idx[gx]][idx[x]] = (chi(m1, b[0][0]) * chi(m2, b[1][1])) % l
    return M


def check_ind_is_hom(p, l, m1, m2):
    els = [((x, y), (z, w)) for x in range(p) for y in range(p) for z in range(p) for w in range(p) if (x * w - y * z) % p]
    rng = random.Random(0)
    for _ in range(100):
        g, h = rng.choice(els), rng.choice(els)
        gh = bnmod.mat_mul(g, h, p)
        assert ind_matrix(gh, m1, m2, p, l) == fplin.mat_mul(ind_matrix(g, m1, m2, p, l), ind_matrix(h, m1, m2, p, l), l)
    return True


def find_embedding(Xs, Ys, s, t, l):
    """Phi (t x s, injective) with Phi X_k = Y_k Phi."""
    rows = []
    for X, Y in zip(Xs, Ys):
        for i in range(t):
            for j in range(s):
                row = [0] * (t * s)
                for u in range(s):
                    row[i * s + u] = (row[i * s + u] + X[u][j]) % l
                for u in range(t):
                    row[u * s + j] = (row[u * s + j] - Y[i][u]) % l
                rows.append(row)
    N = fplin.nullspace(rows, l)
    rng = random.Random(1)
    for _ in range(30):
        v = [0] * (t * s)
        for u in N:
            c = rng.randrange(l)
            v = [(x + c * y) % l for x, y in zip(v, u)]
        Phi = [v[i * s:(i + 1) * s] for i in range(t)]
        if Phi and fplin.rank(Phi, l) == s:
            return Phi
    return None


def identify_blocks(p, l, seed=20261104):
    gens = bnmod.standard_generators(p, 2)
    cb = cert_b.build(p, 2, 2, l, gens, random.Random(seed))
    Q = modules.QuotientModule(bnmod.BN(p, 2, 2), l)
    mats = [Q.rho(g) for g in gens]
    blocks = produce.diagonal_blocks(mats, cb["T"], cb["sizes"], cb["d"], l)
    out = []
    for j, s in enumerate(cb["sizes"]):
        found = []
        if s == p + 1:
            for m1 in range(p - 1):
                for m2 in range(m1 + 1, p - 1):
                    Ys = [ind_matrix(g, m1, m2, p, l) for g in gens]
                    if find_iso(blocks[j], Ys, s, l) is not None:
                        found.append(("PS", m1, m2))
        elif s == p:
            for m in range(p - 1):
                Ys = [ind_matrix(g, m, m, p, l) for g in gens]
                if find_embedding(blocks[j], Ys, s, p + 1, l) is not None:
                    found.append(("St", m))
        elif s == 1:
            found.append(("1-dim",))
        else:
            found.append(("not PS/St: dim %d" % s,))
        out.append(found)
    return cb["sizes"], out


if __name__ == "__main__":
    import sys
    p, l = int(sys.argv[1]), int(sys.argv[2])
    if p <= 5:
        for m1 in range(p - 1):
            for m2 in range(p - 1):
                check_ind_is_hom(p, l, m1, m2)
    sizes, ids = identify_blocks(p, l)
    print("p", p, "l", l, "factor sizes", sizes)
    for j, f in enumerate(ids):
        print(j, f)
