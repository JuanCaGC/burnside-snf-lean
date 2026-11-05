"""R8 (T9): identify the composition factors of M (x) F_p (defining characteristic, GL_2(F_p)) up to ISOMORPHISM, by explicit
intertwiners with the models  L(a,b) = Sym^a(natural) (x) det^b.   UNTRUSTED producer; the Lean file re-checks `Phi X_k = Y_k Phi`.

Conventions (column convention, rho_{gh} = rho_g rho_h): the natural module has the generator g = [[a,b],[c,d]] acting by the matrix g;
Sym^n has basis e1^(n-i) e2^i  (i = 0..n) and g acts by the n-th symmetric power matrix; det^b multiplies by det(g)^b.
"""
import random

from . import bn as bnmod, cert_b, fplin


def sym_power(g, n, l):
    """matrix of Sym^n(g) in the basis e1^(n-i) e2^i, columns = images:  g e1 = a e1 + c e2,  g e2 = b e1 + d e2."""
    (a, b), (c, d) = g
    cols = []
    for i in range(n + 1):
        # (a e1 + c e2)^(n-i) (b e1 + d e2)^i  as a polynomial in t = e2/e1  (coefficient of t^k = coeff of e1^(n-k) e2^k)
        poly = [1]
        for _ in range(n - i):
            poly = polymul(poly, [a % l, c % l], l)
        for _ in range(i):
            poly = polymul(poly, [b % l, d % l], l)
        poly += [0] * (n + 1 - len(poly))
        cols.append(poly)
    return fplin.transpose(cols)


def polymul(f, g, l):
    r = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            r[i + j] = (r[i + j] + x * y) % l
    return r


def model(g, a, b, l):
    det = (g[0][0] * g[1][1] - g[0][1] * g[1][0]) % l
    S = sym_power(g, a, l)
    return fplin.mat_scale(pow(det, b, l), S, l)


def check_model_is_hom(l, a, b):
    """Y_{gh} = Y_g Y_h for all g,h in GL_2(F_l) (sanity test of the model, l = p)."""
    els = [((x, y), (z, w)) for x in range(l) for y in range(l) for z in range(l) for w in range(l) if (x * w - y * z) % l]
    rng = random.Random(0)
    for _ in range(200):
        g, h = rng.choice(els), rng.choice(els)
        gh = bnmod.mat_mul(g, h, l)
        assert model(gh, a, b, l) == fplin.mat_mul(model(g, a, b, l), model(h, a, b, l), l)
    return True


def find_iso(Xs, Ys, s, l):
    """Phi (s x s, invertible) with Phi X_k = Y_k Phi for all k, or None.  Solves the linear system for the s^2 entries of Phi."""
    rows = []
    for X, Y in zip(Xs, Ys):
        for i in range(s):
            for j in range(s):
                # (Phi X - Y Phi)[i][j] = sum_t Phi[i][t] X[t][j] - sum_t Y[i][t] Phi[t][j]
                row = [0] * (s * s)
                for t in range(s):
                    row[i * s + t] = (row[i * s + t] + X[t][j]) % l
                    row[t * s + j] = (row[t * s + j] - Y[i][t]) % l
                rows.append(row)
    N = fplin.nullspace(rows, l)
    if not N:
        return None
    # absolutely irreducible modules: Hom is <= 1-dimensional, but be safe and search combinations
    rng = random.Random(1)
    for _ in range(50):
        v = [0] * (s * s)
        for u in N:
            c = rng.randrange(l)
            v = [(x + c * y) % l for x, y in zip(v, u)]
        Phi = [v[i * s:(i + 1) * s] for i in range(s)]
        if fplin.rank(Phi, l) == s:
            return Phi
    return None


def identify_blocks(p, seed=20261104):
    """for M (x) F_p, p odd prime, r = n = 2: the chain of cert B (same seed as export_lean) and the (a,b) of every composition factor."""
    gens = bnmod.standard_generators(p, 2)
    cb = cert_b.build(p, 2, 2, p, gens, random.Random(seed))
    from . import produce, modules
    Q = modules.QuotientModule(bnmod.BN(p, 2, 2), p)
    mats = [Q.rho(g) for g in gens]
    blocks = produce.diagonal_blocks(mats, cb["T"], cb["sizes"], cb["d"], p)
    out = []
    for j, s in enumerate(cb["sizes"]):
        found = None
        for a in range(p):
            if a + 1 != s:
                continue
            for b in range(p - 1):
                Ys = [model(g, a, b, p) for g in gens]
                Phi = find_iso(blocks[j], Ys, s, p)
                if Phi is not None:
                    assert found is None, "two models fit?!"
                    found = (a, b, Phi)
        out.append(found)
    return gens, cb["sizes"], out


if __name__ == "__main__":
    import sys
    p = int(sys.argv[1])
    for a in range(p):
        for b in range(p - 1):
            if p <= 5:
                check_model_is_hom(p, a, b)
    gens, sizes, ids = identify_blocks(p)
    print("p", p, "factor sizes", sizes)
    for j, f in enumerate(ids):
        print(j, None if f is None else ("L(a=%d) (x) det^%d" % (f[0], f[1])))
