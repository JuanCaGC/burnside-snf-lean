"""UNTRUSTED producers: MeatAxe-style search for composition series and Norton certificates over F_l.
Only the OUTPUT (T, block sizes, programs, vectors) is ever believed, after cert_b.check re-verifies it."""
import random
from . import fplin, slp as slpmod


def random_element(mats, d, l, rng, nterms=3, maxlen=6):
    """returns (matrix, program): a = sum_t c_t * (random word in the rho_i), nterms terms."""
    prog, vals = [], []

    def emit(ins, val):
        prog.append(ins)
        vals.append(val)
        return len(prog) - 1

    term_ids = []
    for _ in range(nterms):
        L = rng.randint(1, maxlen)
        cur = None
        for _ in range(L):
            i = rng.randrange(len(mats))
            g = emit(("g", i), mats[i])
            if cur is None:
                cur = g
            else:
                cur = emit(("mul", cur, g), fplin.mat_mul(vals[cur], mats[i], l))
        c = rng.randrange(1, l) if l > 2 else 1
        if c != 1:
            cur = emit(("smul", c, cur), fplin.mat_scale(c, vals[cur], l))
        term_ids.append(cur)
    acc = term_ids[0]
    for t in term_ids[1:]:
        acc = emit(("add", acc, t), fplin.mat_add(vals[acc], vals[t], l))
    if rng.random() < 0.3:
        one = emit(("one",), fplin.identity(d))
        c = rng.randrange(1, l) if l > 2 else 1
        if c != 1:
            one = emit(("smul", c, one), fplin.mat_scale(c, vals[one], l))
        acc = emit(("add", acc, one), fplin.mat_add(vals[acc], vals[one], l))
    return vals[acc], prog


def annihilator(basis_rows, d, l):
    """vectors x with <r, x> = 0 for all r in basis_rows."""
    return fplin.nullspace(basis_rows, l)


def analyze(mats, d, l, rng, max_tries=2000):
    """('irreducible', (prog, v, w))  or  ('sub', basis of a proper invariant subspace)."""
    if d == 1:
        return "irreducible", ([("one",)], [1], [1])
    mats_t = [fplin.transpose(m) for m in mats]
    for _ in range(max_tries):
        a, prog = random_element(mats, d, l, rng)
        N = fplin.nullspace(a, l)
        if not N:
            continue
        at = fplin.transpose(a)
        if len(N) == 1:
            v = N[0]
            S, basis = fplin.spin([v], mats, d, l)
            if S.dim < d:
                return "sub", basis
            w = fplin.nullspace(at, l)[0]
            S2, basis2 = fplin.spin([w], mats_t, d, l)
            if S2.dim < d:
                return "sub", annihilator(basis2, d, l)
            return "irreducible", (prog, v, w)
        # nullity > 1: look for any proper spin among a few vectors of ker a and ker a^T
        for _ in range(6):
            v = [0] * d
            for u in N:
                c = rng.randrange(l)
                v = [(x + c * y) % l for x, y in zip(v, u)]
            if not any(v):
                continue
            S, basis = fplin.spin([v], mats, d, l)
            if S.dim < d:
                return "sub", basis
        NT = fplin.nullspace(at, l)
        for _ in range(6):
            w = [0] * d
            for u in NT:
                c = rng.randrange(l)
                w = [(x + c * y) % l for x, y in zip(w, u)]
            if not any(w):
                continue
            S2, basis2 = fplin.spin([w], mats_t, d, l)
            if S2.dim < d:
                return "sub", annihilator(basis2, d, l)
    raise RuntimeError("no decision after max_tries (module may be irreducible but not absolutely irreducible)")


def composition_series(mats, d, l, rng):
    """returns (T, sizes): T invertible d x d (columns = adapted basis), sizes = dims of the composition factors in order
    (bottom first): T^{-1} rho_i T is block upper triangular with square diagonal blocks of the given sizes."""
    kind, data = analyze(mats, d, l, rng)
    if kind == "irreducible":
        return fplin.identity(d), [d]
    U = data
    k = len(U)
    T0 = fplin.extend_to_basis(U, d, l)
    T0inv = fplin.mat_inverse(T0, l)
    S = [fplin.mat_mul(fplin.mat_mul(T0inv, m, l), T0, l) for m in mats]
    A = [[row[:k] for row in s[:k]] for s in S]
    B = [[row[k:] for row in s[k:]] for s in S]
    TU, sU = composition_series(A, k, l, rng)
    TQ, sQ = composition_series(B, d - k, l, rng)
    # T = T0 * blockdiag(TU, TQ)
    D = fplin.zeros(d, d)
    for i in range(k):
        for j in range(k):
            D[i][j] = TU[i][j]
    for i in range(d - k):
        for j in range(d - k):
            D[k + i][k + j] = TQ[i][j]
    return fplin.mat_mul(T0, D, l), sU + sQ


def diagonal_blocks(mats, T, sizes, d, l):
    """out[j][i] = j-th diagonal block (of size sizes[j]) of T^{-1} rho_i T."""
    Tinv = fplin.mat_inverse(T, l)
    S = [fplin.mat_mul(fplin.mat_mul(Tinv, m, l), T, l) for m in mats]
    out, off = [], 0
    for s in sizes:
        out.append([[[M[off + a][off + b] for b in range(s)] for a in range(s)] for M in S])
        off += s
    return out
