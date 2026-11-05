"""R8: characters and Brauer characters of GL_2(F_p)-modules, EXACT arithmetic (integers, Fractions, F_{p^2}).  Odd p only.

Two computations (both UNTRUSTED producers of COMPUTED evidence; nothing here is a Lean certificate):

(A) ORDINARY character of  M = B_2(F_p^2) (x) Q  and its decomposition into irreducible complex characters of GL_2(F_p).
    chi_M(g) = trace of g on M (x) F_l for a prime l > 2*rank(M) not dividing |torsion| (so M (x) F_l = (M/tors) (x) F_l and the
    trace, an integer of absolute value <= dim, is recovered from its residue by the symmetric lift).
    The irreducible characters used are the textbook ones (Fulton-Harris section 5.2; READ from memory, NOT re-derived):
        class      a_x = xI        b_x = [[x,1],[0,x]]    c_{x,y} = diag(x,y) (x != y)   d_L (eigenvalues L, L^p in F_{p^2} \\ F_p)
        nu o det   nu(x)^2         nu(x)^2                nu(x)nu(y)                      nu(L^{p+1})
        St (x) nu  p nu(x)^2       0                      nu(x)nu(y)                      -nu(L^{p+1})
        PS(n1,n2)  (p+1)n1n2(x)    n1n2(x)                n1(x)n2(y)+n1(y)n2(x)           0           (n1 != n2, unordered pair)
        Cusp(phi)  (p-1)phi(x)     -phi(x)                0                               -(phi(L)+phi(L^p))     (phi != phi^p, phi ~ phi^p)
    Values are elements of Z[zeta], zeta = exp(2 pi i/(p^2-1)), represented EXACTLY as integer vectors reduced modulo the
    cyclotomic polynomial.  The decomposition is accepted only if  sum m_i deg_i = dim  and  sum m_i^2 = <chi_M, chi_M>  (two
    independent consistency checks; the table itself is not verified here: its own orthogonality relations ARE tested, see tests).

(B) BRAUER character of  M (x) F_p  (defining characteristic) at the p-regular classes, as eigenvalue multiplicities in F_{p^2}^*,
    compared with the Brauer characters of the simple modules  L(a) (x) det^b  (Sym^a of the natural module, 0<=a<=p-1,
    b mod p-1; Steinberg's classification, READ from memory) -> multiplicities of composition factors.  The Brauer lift is the
    fixed isomorphism  zeta_{F_{p^2}} |-> exp(2 pi i/(p^2-1)); the equality of the multisets of eigenvalues is the (finer) exact test.
"""
from fractions import Fraction
from math import gcd

from . import bn as bnmod, modules


# ------------------------------------------------------------------ F_{p^2}
class GF2:
    """F_{p^2} = F_p[t]/(t^2 - nr), elements (a,b) = a + b t.  zeta = a fixed generator of the cyclic group F_{p^2}^*."""

    def __init__(self, p):
        assert p % 2 == 1
        self.p = p
        self.nr = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
        self.N = p * p - 1
        for a in range(p):
            for b in range(1, p):
                z = (a, b)
                if self.order(z) == self.N:
                    self.zeta = z
                    break
            else:
                continue
            break
        self.pw = [(1, 0)]
        for _ in range(self.N - 1):
            self.pw.append(self.mul(self.pw[-1], self.zeta))
        self.log = {z: k for k, z in enumerate(self.pw)}
        assert len(self.log) == self.N

    def mul(self, x, y):
        p = self.p
        return ((x[0] * y[0] + self.nr * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

    def order(self, z):
        o, x = 1, z
        while x != (1, 0):
            x = self.mul(x, z)
            o += 1
            if o > self.N:
                return 0
        return o

    def add(self, x, y):
        return ((x[0] + y[0]) % self.p, (x[1] + y[1]) % self.p)

    def neg(self, x):
        return ((-x[0]) % self.p, (-x[1]) % self.p)

    def sub(self, x, y):
        return self.add(x, self.neg(y))

    def from_fp(self, a):
        return (a % self.p, 0)


# ------------------------------------------------------------------ cyclotomic arithmetic: Z[x]/(Phi_N)
_cyc_cache = {}


def _polydiv(num, den):
    """exact division of integer polynomials (coefficient lists, low degree first, den monic)."""
    num = num[:]
    q = [0] * (len(num) - len(den) + 1)
    for i in range(len(q) - 1, -1, -1):
        c = num[i + len(den) - 1]
        q[i] = c
        for j, dj in enumerate(den):
            num[i + j] -= c * dj
    assert all(x == 0 for x in num), "inexact division"
    return q


def cyclotomic(n):
    if n in _cyc_cache:
        return _cyc_cache[n]
    poly = [-1] + [0] * (n - 1) + [1]          # x^n - 1
    for d in range(1, n):
        if n % d == 0:
            poly = _polydiv(poly, cyclotomic(d))
    _cyc_cache[n] = poly
    return poly


class Cyc:
    """element of Q(zeta_N): dict exponent mod N -> Fraction, reduced lazily by `norm()` modulo Phi_N."""

    def __init__(self, N, d=None):
        self.N = N
        self.d = {} if d is None else d

    @staticmethod
    def zeta(N, k, c=1):
        return Cyc(N, {k % N: Fraction(c)})

    def __add__(self, o):
        r = dict(self.d)
        for k, v in o.d.items():
            r[k] = r.get(k, 0) + v
        return Cyc(self.N, r)

    def scale(self, c):
        return Cyc(self.N, {k: v * c for k, v in self.d.items()})

    def __mul__(self, o):
        r = {}
        for k1, v1 in self.d.items():
            for k2, v2 in o.d.items():
                k = (k1 + k2) % self.N
                r[k] = r.get(k, 0) + v1 * v2
        return Cyc(self.N, r)

    def conj(self):
        return Cyc(self.N, {(-k) % self.N: v for k, v in self.d.items()})

    def norm(self):
        """canonical form: coefficient list of length phi(N) (reduction of the polynomial modulo Phi_N)."""
        phi = cyclotomic(self.N)
        deg = len(phi) - 1
        c = [Fraction(0)] * self.N
        for k, v in self.d.items():
            c[k] += v
        for i in range(self.N - 1, deg - 1, -1):
            if c[i] != 0:
                f = c[i]
                for j, pj in enumerate(phi):
                    c[i - deg + j] -= f * pj
        return tuple(c[:deg])

    def as_int(self):
        n = self.norm()
        assert all(x == 0 for x in n[1:]), f"not rational: {n}"
        assert n[0].denominator == 1, f"not an integer: {n[0]}"
        return int(n[0])


# ------------------------------------------------------------------ group data of GL_2(F_p)
class GL2:
    def __init__(self, p):
        self.p = p
        self.F = GF2(p)
        F, N = self.F, self.F.N
        self.N = N
        # F_p^* = <zeta^(p+1)> ; scalar x = zeta^((p+1) u)
        self.fp_exp = {}
        for u in range(p - 1):
            x = F.pw[(p + 1) * u]
            assert x[1] == 0
            self.fp_exp[x[0]] = (p + 1) * u            # element x of F_p^*  ->  exponent k with x = zeta^k
        self.classes = self._classes()

    def _classes(self):
        """list of dicts: kind, size, rep (matrix over F_p), eigenvalue exponents (k1,k2) in Z/(p^2-1)."""
        p, F, N = self.p, self.F, self.N
        out = []
        xs = sorted(self.fp_exp)
        for x in xs:
            k = self.fp_exp[x]
            out.append(dict(kind="a", size=1, rep=((x, 0), (0, x)), ev=(k, k), x=x))
            out.append(dict(kind="b", size=p * p - 1, rep=((x, 1), (0, x)), ev=(k, k), x=x))
        for i, x in enumerate(xs):
            for y in xs[i + 1:]:
                out.append(dict(kind="c", size=p * (p + 1), rep=((x, 0), (0, y)), ev=(self.fp_exp[x], self.fp_exp[y]), x=x, y=y))
        seen = set()
        for k in range(N):
            if k % (p + 1) == 0:
                continue
            kk = (p * k) % N
            if kk in seen or k in seen:
                continue
            seen.add(k)
            lam, lam2 = F.pw[k], F.pw[kk]
            tr = F.add(lam, lam2)
            nm = F.mul(lam, lam2)
            assert tr[1] == 0 and nm[1] == 0
            out.append(dict(kind="d", size=p * (p - 1), rep=((0, (-nm[0]) % p), (1, tr[0])), ev=(k, kk), k=k))
        order = p * (p * p - 1) * (p - 1)
        assert sum(c["size"] for c in out) == order, (sum(c["size"] for c in out), order)
        assert len(out) == p * p - 1
        return out


def ev_of_matrix(g, p, F):
    """exponent pair of the eigenvalues of g in GL_2(F_p) when g is diagonalisable over F_{p^2}, using a polynomial root search."""
    tr, det = (g[0][0] + g[1][1]) % p, (g[0][0] * g[1][1] - g[0][1] * g[1][0]) % p
    roots = [k for k in range(F.N) if F.add(F.sub(F.mul(F.pw[k], F.pw[k]), F.mul(F.from_fp(tr), F.pw[k])), F.from_fp(det)) == (0, 0)]
    return tr, det, roots


# ------------------------------------------------------------------ (A) ordinary characters
def sym_lift(x, l):
    x %= l
    return x - l if x > l // 2 else x


def trace_on_quotient(Q, perm):
    """trace of the permutation action `perm` on M (x) F_l (row convention; the trace equals that of rho_g = A_g^T)."""
    tr = 0
    for i, f in enumerate(Q.free):
        tr += Q.coords(perm[f])[i]
    return tr % Q.l


def class_values_ordinary(p, l):
    """chi_M on the classes of GL_2(F_p) (integers) for M = B_2(F_p^2) (x) Q, via the trace on M (x) F_l."""
    G = GL2(p)
    bn = bnmod.BN(p, 2, 2)
    Q = modules.QuotientModule(bn, l)
    vals = []
    for c in G.classes:
        perm = bn.symbol_perm(c["rep"])
        vals.append(sym_lift(trace_on_quotient(Q, perm), l))
    return G, Q.d, vals


def irreps(G):
    """list of (name, degree, value-function on a class -> Cyc).  Characters nu_m(x)=exp(2 pi i m u/(p-1)) for x = zeta^((p+1)u)."""
    p, N = G.p, G.N

    def nu(m, c_exp):            # nu_m on the scalar zeta^c_exp  (c_exp multiple of p+1):  zeta_N^(m*c_exp)
        return Cyc.zeta(N, m * c_exp)

    def phi(m, k):               # phi_m on zeta^k
        return Cyc.zeta(N, m * k)

    out = []
    for m in range(p - 1):
        def lin(c, m=m):
            k1, k2 = c["ev"]
            return phi(m, k1 + k2)
        out.append((f"det^{m}", 1, lin))

        def st(c, m=m):
            k1, k2 = c["ev"]
            if c["kind"] == "a":
                return phi(m, k1 + k2).scale(p)
            if c["kind"] == "b":
                return Cyc(N)
            if c["kind"] == "c":
                return phi(m, k1 + k2)
            return phi(m, k1 + k2).scale(-1)
        out.append((f"St*det^{m}", p, st))
    for m1 in range(p - 1):
        for m2 in range(m1 + 1, p - 1):
            def ps(c, m1=m1, m2=m2):
                k1, k2 = c["ev"]
                if c["kind"] == "a":
                    return (phi(m1, k1) * phi(m2, k1)).scale(p + 1)
                if c["kind"] == "b":
                    return phi(m1, k1) * phi(m2, k1)
                if c["kind"] == "c":
                    return phi(m1, k1) * phi(m2, k2) + phi(m1, k2) * phi(m2, k1)
                return Cyc(N)
            out.append((f"PS({m1},{m2})", p + 1, ps))
    seen = set()
    for m in range(N):
        if (m * (p - 1)) % N == 0:           # phi^p = phi  iff  m(p-1) = 0 mod N  iff  (p+1) | m
            continue
        mm = (m * p) % N
        if mm in seen or m in seen:
            continue
        seen.add(m)

        def cu(c, m=m):
            k1, k2 = c["ev"]
            if c["kind"] == "a":
                return phi(m, k1).scale(p - 1)
            if c["kind"] == "b":
                return phi(m, k1).scale(-1)
            if c["kind"] == "c":
                return Cyc(N)
            return (phi(m, k1) + phi(m, k2)).scale(-1)
        out.append((f"Cusp({m})", p - 1, cu))
    return out


def inner(G, f, h):
    """<f,h> = (1/|G|) sum_c |c| f(c) conj(h(c)); f,h : lists of Cyc over G.classes (or ints)."""
    order = G.p * (G.p * G.p - 1) * (G.p - 1)
    s = Cyc(G.N)
    for c, a, b in zip(G.classes, f, h):
        s = s + (a * b.conj()).scale(c["size"])
    return s.scale(Fraction(1, order))


def decompose(p, l, verbose=False):
    G, d, vals = class_values_ordinary(p, l)
    chi = [Cyc.zeta(G.N, 0, v) for v in vals]
    tab = irreps(G)
    # sanity: orthonormality of the table (tests the transcription of the character table)
    res = {}
    for name, deg, fn in tab:
        col = [fn(c) for c in G.classes]
        res[name] = (deg, inner(G, chi, col).as_int(), col)
    ntot = sum(deg * m for deg, m, _ in res.values())
    nrm = inner(G, chi, chi).as_int()
    sq = sum(m * m for _, m, _ in res.values())
    return dict(p=p, l=l, dim=d, G=G, chi=vals, mult={k: (v[0], v[1]) for k, v in res.items()}, dim_check=(ntot, d), norm_check=(sq, nrm), table=res)


def table_orthonormal(p):
    G = GL2(p)
    tab = irreps(G)
    cols = [[fn(c) for c in G.classes] for _, _, fn in tab]
    for i in range(len(tab)):
        for j in range(i, len(tab)):
            v = inner(G, cols[i], cols[j]).as_int()
            assert v == (1 if i == j else 0), (tab[i][0], tab[j][0], v)
    assert sum(deg * deg for _, deg, _ in tab) == p * (p * p - 1) * (p - 1)
    return len(tab)


def summarize(dec):
    G = dec["G"]
    p = dec["p"]
    st = {k: m for k, (deg, m) in dec["mult"].items() if k.startswith("St")}
    ps = [(k, m) for k, (deg, m) in dec["mult"].items() if k.startswith("PS") and m]
    cu = [(k, m) for k, (deg, m) in dec["mult"].items() if k.startswith("Cusp") and m]
    lin = {k: m for k, (deg, m) in dec["mult"].items() if k.startswith("det") and m}
    return st, ps, cu, lin


# ------------------------------------------------------------------ (B) Brauer characters in defining characteristic
def hessenberg_charpoly(A, l):
    """characteristic polynomial (monic, coefficients low->high) of a square matrix over F_l, by reduction to Hessenberg form."""
    n = len(A)
    H = [row[:] for row in A]
    for m in range(1, n - 1):
        piv = next((i for i in range(m, n) if H[i][m - 1] % l), None)
        if piv is None:
            continue
        if piv != m:
            H[piv], H[m] = H[m], H[piv]
            for row in H:
                row[piv], row[m] = row[m], row[piv]
        iv = pow(H[m][m - 1], -1, l)
        for i in range(m + 1, n):
            u = (H[i][m - 1] * iv) % l
            if u:
                Hi, Hm = H[i], H[m]
                for j in range(n):
                    Hi[j] = (Hi[j] - u * Hm[j]) % l
                for row in H:
                    row[m] = (row[m] + u * row[i]) % l
    # recurrence  p_0 = 1,  p_k = (x - h_kk) p_{k-1} - sum_{i=1}^{k-1} h_{k-i,k} (prod_{j=k-i+1}^{k} h_{j,j-1}) p_{k-i-1}
    P = [[1]]
    for k in range(1, n + 1):
        prev = P[k - 1]
        cur = [0] + prev[:]                              # x * p_{k-1}
        hk = H[k - 1][k - 1]
        for t, c in enumerate(prev):
            cur[t] = (cur[t] - hk * c) % l
        for i in range(1, k):
            coef = H[k - i - 1][k - 1]
            for j in range(k - i + 1, k + 1):
                coef = (coef * H[j - 1][j - 2]) % l
            if coef:
                q = P[k - i - 1]
                for t2, c in enumerate(q):
                    cur[t2] = (cur[t2] - coef * c) % l
        P.append([x % l for x in cur])
    return P[n]


def eigen_multiplicities(poly, F):
    """multiplicities of the eigenvalues zeta^k in F_{p^2} for a monic polynomial over F_p that splits over F_{p^2}:
    returns a tuple m of length p^2-1."""
    p, N = F.p, F.N
    f = [(c, 0) for c in poly]
    m = [0] * N
    for k in range(N):
        lam = F.pw[k]
        while len(f) > 1:
            # synthetic division by (x - lam)
            deg = len(f) - 1
            q = [None] * deg
            carry = f[deg]
            for i in range(deg - 1, -1, -1):
                q[i] = carry
                carry = F.add(f[i], F.mul(carry, lam))
            if carry != (0, 0):
                break
            f = q
            m[k] += 1
    assert len(f) == 1, "characteristic polynomial does not split over F_{p^2} (element not p-regular?)"
    return tuple(m)


def brauer_of_module(p, rho_of_class):
    """eigenvalue-multiplicity vectors at the p-regular classes (kinds a, c, d)."""
    G = GL2(p)
    out = {}
    for ci, c in enumerate(G.classes):
        if c["kind"] == "b":
            continue
        A = rho_of_class(c)
        poly = hessenberg_charpoly(A, p)
        out[ci] = eigen_multiplicities(poly, G.F)
    return G, out


def simple_eigs(G, a, b, c):
    """multiset of exponents of the eigenvalues of g in  Sym^a(natural) (x) det^b  for the class c."""
    N = G.N
    k1, k2 = c["ev"]
    m = [0] * N
    for i in range(a + 1):
        m[(i * k1 + (a - i) * k2 + b * (k1 + k2)) % N] += 1
    return tuple(m)


def decompose_brauer(p, rho_of_class, d):
    """solve  M = sum n_{a,b} L(a,b)  on all p-regular classes; returns dict (a,b)->n and the residual check."""
    G, bm = brauer_of_module(p, rho_of_class)
    unknowns = [(a, b) for a in range(p) for b in range(p - 1)]
    rows, rhs = [], []
    for ci, mvec in bm.items():
        c = G.classes[ci]
        cols = [simple_eigs(G, a, b, c) for a, b in unknowns]
        for k in range(G.N):
            rows.append([Fraction(col[k]) for col in cols])
            rhs.append(Fraction(mvec[k]))
    # exact Gauss-Jordan on [rows | rhs]
    n = len(unknowns)
    M = [r + [v] for r, v in zip(rows, rhs)]
    piv, r = [], 0
    for cidx in range(n):
        pr = next((i for i in range(r, len(M)) if M[i][cidx] != 0), None)
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        iv = 1 / M[r][cidx]
        M[r] = [x * iv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][cidx] != 0:
                f = M[i][cidx]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(cidx)
        r += 1
    inconsistent = any(all(x == 0 for x in M[i][:n]) and M[i][n] != 0 for i in range(r, len(M)))
    assert not inconsistent, "the Brauer character of M is NOT a combination of the L(a,b)"
    assert len(piv) == n, "L(a,b) Brauer characters are dependent on these classes?!"
    sol = {unknowns[cidx]: M[i][n] for i, cidx in enumerate(piv)}
    assert all(v.denominator == 1 and v >= 0 for v in sol.values()), sol
    sol = {k: int(v) for k, v in sol.items() if v}
    assert sum((a + 1) * m for (a, b), m in sol.items()) == d
    return sol


def rho_of_class_factory(p, l):
    bn = bnmod.BN(p, 2, 2)
    Q = modules.QuotientModule(bn, l)

    def f(c):
        return Q.rho(c["rep"])
    return f, Q.d


# ------------------------------------------------------------------ (A) vs (B): reduction mod p of the ordinary character
def crosscheck(p, l):
    """Brauer character of the F_p-composition factors of M (x) F_p (computed from eigenvalues of M (x) F_p, part B) versus the restriction
    to the p-regular classes of the ordinary character chi_M (part A, computed from M (x) F_l):
        sum_{a>=1} n_{a,b} Br(L(a,b))  ==  chi_M |_{p-regular}        (exactly, in Z[zeta_{p^2-1}], class by class)
    The factors L(0,b) (1-dimensional) are the p-torsion of M (M (x) F_p = (M/tors) (x) F_p + tors (x) F_p); their number is
    reported and must equal dim_{F_p}(M (x) F_p) - rank."""
    f, d = rho_of_class_factory(p, p)
    sol = decompose_brauer(p, f, d)
    G, rank, vals = class_values_ordinary(p, l)
    N = G.N
    ok = True
    for ci, c in enumerate(G.classes):
        if c["kind"] == "b":
            continue
        lhs = Cyc(N)
        for (a, b), n in sol.items():
            if a == 0:
                continue
            m = simple_eigs(G, a, b, c)
            for k, mult in enumerate(m):
                if mult:
                    lhs = lhs + Cyc.zeta(N, k, mult * n)
        rhs = Cyc.zeta(N, 0, vals[ci])
        diff = lhs + rhs.scale(-1)
        if any(x != 0 for x in diff.norm()):
            ok = False
    n_one_dim = sum(n for (a, b), n in sol.items() if a == 0)
    return dict(ok=ok, mod_p_dim=d, rank=rank, one_dim_factors=sorted((b, n) for (a, b), n in sol.items() if a == 0), n_one_dim=n_one_dim)
