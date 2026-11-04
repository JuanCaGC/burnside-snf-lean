"""Exact linear algebra over F_l (l prime) and over Q (l=None).  Standard library only.  Matrices are lists of rows
(lists); vectors are lists.  TRUSTED by the checkers: keep it small and boring.

Module convention (column vectors):  a representation is a list of d x d matrices rho_i acting by x |-> rho_i x.
"""
from fractions import Fraction


# ------------------------------------------------------------------ scalars
def inv(a, l):
    if l is None:
        return 1 / Fraction(a)
    a %= l
    if a == 0:
        raise ZeroDivisionError
    return pow(a, -1, l)


def red(a, l):
    return Fraction(a) if l is None else a % l


# ------------------------------------------------------------------ dense matrices
def identity(d):
    return [[1 if i == j else 0 for j in range(d)] for i in range(d)]


def zeros(m, n):
    return [[0] * n for _ in range(m)]


def transpose(A):
    return [list(c) for c in zip(*A)] if A else []


def mat_mul(A, B, l):
    if not A:
        return []
    n = len(B[0]) if B else 0
    out = []
    for row in A:
        acc = [0] * n
        for k, a in enumerate(row):
            if a:
                Bk = B[k]
                for j in range(n):
                    acc[j] += a * Bk[j]
        out.append([x % l for x in acc] if l is not None else acc)
    return out


def mat_vec(A, v, l):
    out = [sum(a * x for a, x in zip(row, v)) for row in A]
    return [x % l for x in out] if l is not None else out


def mat_add(A, B, l):
    return [[(a + b) % l if l is not None else a + b for a, b in zip(r, s)] for r, s in zip(A, B)]


def mat_scale(c, A, l):
    return [[(c * a) % l if l is not None else c * a for a in r] for r in A]


def rref(M, l):
    """reduced row echelon form of a dense matrix; returns (rows, pivots)."""
    M = [[red(x, l) for x in row] for row in M]
    m = len(M)
    n = len(M[0]) if m else 0
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, m) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        iv = inv(M[r][c], l)
        M[r] = [(x * iv) % l if l is not None else x * iv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                Mr = M[r]
                M[i] = [(x - f * y) % l if l is not None else x - f * y for x, y in zip(M[i], Mr)]
        piv.append(c)
        r += 1
        if r == m:
            break
    return M[:r], piv


def rank(M, l):
    return len(rref(M, l)[1]) if M else 0


def nullspace(A, l):
    """basis (list of vectors x) of {x : A x = 0}."""
    n = len(A[0]) if A else 0
    if not A:
        return [[1 if i == j else 0 for i in range(n)] for j in range(n)]
    R, piv = rref(A, l)
    free = [c for c in range(n) if c not in set(piv)]
    out = []
    for f in free:
        x = [0] * n
        x[f] = 1
        for i, c in enumerate(piv):
            x[c] = (-R[i][f]) % l if l is not None else -R[i][f]
        out.append(x)
    return out


def mat_inverse(A, l):
    d = len(A)
    aug = [list(A[i]) + [1 if i == j else 0 for j in range(d)] for i in range(d)]
    R, piv = rref(aug, l)
    if piv[:d] != list(range(d)) or len(piv) < d:
        raise ValueError("singular matrix")
    return [row[d:] for row in R]


def solve_left(B, rows_basis, l):
    """not used by checkers"""
    raise NotImplementedError


# ------------------------------------------------------------------ subspaces
class Span:
    """subspace of F^d kept in echelon form for membership tests / spinning."""

    def __init__(self, d, l):
        self.d, self.l = d, l
        self.rows = []  # list of (pivot, vector with 1 at pivot)

    def reduce(self, v):
        v = [red(x, self.l) for x in v]
        for p, row in self.rows:
            if v[p] != 0:
                f = v[p]
                v = [(x - f * y) % self.l if self.l is not None else x - f * y for x, y in zip(v, row)]
        return v

    def add(self, v):
        v = self.reduce(v)
        p = next((i for i, x in enumerate(v) if x != 0), None)
        if p is None:
            return False
        iv = inv(v[p], self.l)
        v = [(x * iv) % self.l if self.l is not None else x * iv for x in v]
        self.rows.append((p, v))
        return True

    def contains(self, v):
        return all(x == 0 for x in self.reduce(v))

    @property
    def dim(self):
        return len(self.rows)


def spin(vectors, mats, d, l):
    """smallest subspace containing `vectors` and stable under every matrix in `mats` (x |-> M x).
    returns (Span, basis) where basis is the list of vectors added (each is M-image-closed in the end)."""
    S = Span(d, l)
    basis, queue = [], []
    for v in vectors:
        if S.add(v):
            basis.append(list(v))
            queue.append(list(v))
    while queue:
        v = queue.pop()
        for M in mats:
            w = mat_vec(M, v, l)
            if S.add(w):
                basis.append(w)
                queue.append(w)
    return S, basis


def extend_to_basis(basis, d, l):
    """columns: returns T (d x d, invertible) whose first len(basis) columns are `basis`."""
    S = Span(d, l)
    cols = []
    for v in basis:
        assert S.add(v), "dependent input"
        cols.append(list(v))
    for i in range(d):
        e = [1 if j == i else 0 for j in range(d)]
        if S.add(e):
            cols.append(e)
    return transpose(cols)
