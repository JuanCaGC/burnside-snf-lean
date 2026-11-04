#!/usr/bin/env python3
"""UNTRUSTED Smith-normal-form producer (task C2, Step D).

Input : an integer matrix A (m x n), either
          * "matrix text" written by Lean (`Dump.lean ... matrix`): first line `m n`, then m rows; or
          * a certificate file of `certs/` (`--from-cert`), taking its first `A (m x n)` block.
Output: a certificate file in the format of `certs/*.txt` (a title line `NAME n=N; ...`, then the blocks
        `A`, `U`, `V`, `D`, `Uinv`, `Vinv`, one matrix row per line), with
            U * A * V = D,  U * Uinv = I,  V * Vinv = I,
        D rectangular diagonal with the divisibility chain d0 | d1 | ... (Smith normal form).
`scripts/export_snf.py` turns it into a Lean data module; *Lean re-checks everything* (the kernel
verifies the three identities), so a bug here can only make the final check fail, never prove a false
statement.

Algorithm: sparse integer elimination.  Row operations act on (M, U) and column operations on Uinv
(inverse transposed action); column operations act on (M, V) and the inverse operations on Vinv.
Pivot = nonzero entry of least absolute value; reduce its row and column by Euclidean division;
repeat until the pivot divides the whole remaining block (so the diagonal is a divisibility chain).

usage: snf_py.py INPUT OUTPUT [--name NAME] [--from-cert] [--no-check]
"""
import argparse
import re
import sys


class Mat:
    """Integer matrix as a list of row dicts {col: value} (zeros omitted)."""

    def __init__(self, nrows, ncols, rows=None):
        self.nrows, self.ncols = nrows, ncols
        self.rows = rows if rows is not None else [dict() for _ in range(nrows)]

    @staticmethod
    def identity(k):
        return Mat(k, k, [{i: 1} for i in range(k)])

    @staticmethod
    def from_dense(rows):
        return Mat(len(rows), len(rows[0]) if rows else 0,
                   [{j: v for j, v in enumerate(r) if v} for r in rows])

    def dense(self):
        return [[r.get(j, 0) for j in range(self.ncols)] for r in self.rows]

    # row operations -------------------------------------------------------
    def row_add(self, i, j, k):          # row_i += k * row_j
        ri, rj = self.rows[i], self.rows[j]
        for c, v in rj.items():
            w = ri.get(c, 0) + k * v
            if w:
                ri[c] = w
            else:
                ri.pop(c, None)

    def row_swap(self, i, j):
        self.rows[i], self.rows[j] = self.rows[j], self.rows[i]

    def row_neg(self, i):
        self.rows[i] = {c: -v for c, v in self.rows[i].items()}

    # column operations ----------------------------------------------------
    def col_add(self, i, j, k):          # col_i += k * col_j
        for r in self.rows:
            v = r.get(j)
            if v:
                w = r.get(i, 0) + k * v
                if w:
                    r[i] = w
                else:
                    r.pop(i, None)

    def col_swap(self, i, j):
        for r in self.rows:
            a, b = r.pop(i, None), r.pop(j, None)
            if b is not None:
                r[i] = b
            if a is not None:
                r[j] = a

    def col_neg(self, i):
        for r in self.rows:
            if i in r:
                r[i] = -r[i]


class SNF:
    def __init__(self, A):
        m, n = len(A), len(A[0])
        self.m, self.n = m, n
        self.M = Mat.from_dense(A)
        self.U, self.Uinv = Mat.identity(m), Mat.identity(m)
        self.V, self.Vinv = Mat.identity(n), Mat.identity(n)

    # invariant: U * A * V = M,  Uinv = U^-1,  Vinv = V^-1
    def row_add(self, i, j, k):          # E = I + k e_i e_j^T ; E^-1 = I - k e_i e_j^T
        self.M.row_add(i, j, k)
        self.U.row_add(i, j, k)
        self.Uinv.col_add(j, i, -k)

    def row_swap(self, i, j):
        self.M.row_swap(i, j); self.U.row_swap(i, j); self.Uinv.col_swap(i, j)

    def row_neg(self, i):
        self.M.row_neg(i); self.U.row_neg(i); self.Uinv.col_neg(i)

    def col_add(self, i, j, k):          # F = I + k e_j e_i^T (col_i += k col_j); F^-1 = I - k e_j e_i^T
        self.M.col_add(i, j, k)
        self.V.col_add(i, j, k)
        self.Vinv.row_add(j, i, -k)

    def col_swap(self, i, j):
        self.M.col_swap(i, j); self.V.col_swap(i, j); self.Vinv.row_swap(i, j)

    def col_neg(self, i):
        self.M.col_neg(i); self.V.col_neg(i); self.Vinv.row_neg(i)

    def run(self):
        M, t = self.M, 0
        while t < min(self.m, self.n):
            # entries of the remaining block
            best = None
            for i in range(t, self.m):
                for j, v in M.rows[i].items():
                    if j >= t and (best is None or abs(v) < best[0]):
                        best = (abs(v), i, j)
                        if best[0] == 1:
                            break
                if best is not None and best[0] == 1:
                    break
            if best is None:
                break                       # remaining block is zero
            _, i, j = best
            if i != t:
                self.row_swap(i, t)
            if j != t:
                self.col_swap(j, t)
            changed = True
            while changed:
                changed = False
                p = M.rows[t][t]
                for i in range(t + 1, self.m):          # clear column t below the pivot
                    v = M.rows[i].get(t, 0)
                    if v:
                        self.row_add(i, t, -(v // p))
                        if M.rows[i].get(t, 0):          # remainder: smaller pivot
                            self.row_swap(i, t)
                            changed = True
                            break
                if changed:
                    continue
                p = M.rows[t][t]
                for j in [c for c in list(M.rows[t]) if c > t]:   # clear row t right of the pivot
                    v = M.rows[t].get(j, 0)
                    if v:
                        self.col_add(j, t, -(v // p))
                        if M.rows[t].get(j, 0):
                            self.col_swap(j, t)
                            changed = True
                            break
                if changed:
                    continue
                # divisibility: pivot must divide every entry of the remaining block
                p = M.rows[t][t]
                for i in range(t + 1, self.m):
                    for j, v in M.rows[i].items():
                        if j > t and v % p:
                            self.row_add(t, i, 1)       # bring the bad entry into row t, redo
                            changed = True
                            break
                    if changed:
                        break
            if M.rows[t][t] < 0:
                self.row_neg(t)
            t += 1

    def result(self):
        return dict(A=None, U=self.U.dense(), V=self.V.dense(), D=self.M.dense(),
                    Uinv=self.Uinv.dense(), Vinv=self.Vinv.dense())


def matmul(X, Y):
    cols = list(zip(*Y))
    return [[sum(a * b for a, b in zip(r, c) if a and b) for c in cols] for r in X]


def read_matrix_text(path):
    toks = open(path).read().split("\n")
    m, n = map(int, toks[0].split())
    A = [[int(x) for x in ln.split()] for ln in toks[1:1 + m]]
    assert len(A) == m and all(len(r) == n for r in A), "bad matrix text"
    return A


def read_cert_A(path):
    lines = open(path).read().splitlines()
    for i, ln in enumerate(lines):
        mt = re.fullmatch(r"A \((\d+) x (\d+)\)", ln)
        if mt:
            r = int(mt.group(1))
            return [[int(x) for x in l.split()] for l in lines[i + 1:i + 1 + r]]
    raise SystemExit("no A block")


def write_cert(path, name, nn, A, res):
    out = [f"{name} n={nn}; produced by scripts/snf_py.py (untrusted; Lean re-checks)"]
    for key, M in (("A", A), ("U", res["U"]), ("V", res["V"]), ("D", res["D"]),
                   ("Uinv", res["Uinv"]), ("Vinv", res["Vinv"])):
        out.append(f"{key} ({len(M)} x {len(M[0]) if M else 0})")
        out += [" ".join(map(str, r)) for r in M]
    open(path, "w").write("\n".join(out) + "\n")


def invariants(D):
    return [D[i][i] for i in range(min(len(D), len(D[0])))] + [0] * max(0, len(D[0]) - len(D))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("input"); ap.add_argument("output")
    ap.add_argument("--name", default="BCModel"); ap.add_argument("--nn", type=int, default=2)
    ap.add_argument("--from-cert", action="store_true"); ap.add_argument("--no-check", action="store_true")
    a = ap.parse_args()
    A = read_cert_A(a.input) if a.from_cert else read_matrix_text(a.input)
    s = SNF(A)
    s.run()
    res = s.result()
    D = res["D"]
    if not a.no_check:
        m, n = len(A), len(A[0])
        assert matmul(matmul(res["U"], A), res["V"]) == D, "U A V != D"
        I = lambda k: [[int(i == j) for j in range(k)] for i in range(k)]
        assert matmul(res["U"], res["Uinv"]) == I(m) and matmul(res["Uinv"], res["U"]) == I(m)
        assert matmul(res["V"], res["Vinv"]) == I(n) and matmul(res["Vinv"], res["V"]) == I(n)
        assert all(D[i][j] == 0 for i in range(m) for j in range(n) if i != j), "D not diagonal"
        d = invariants(D)
        nz = [x for x in d if x]
        assert all(y % x == 0 for x, y in zip(nz, nz[1:])), "no divisibility chain"
    d = invariants(D)
    tors = [x for x in d if x > 1]
    free = sum(1 for x in d if x == 0)
    print(f"{a.input}: A is {len(A)}x{len(A[0])}; free rank {free}, torsion invariants {tors}", file=sys.stderr)
    write_cert(a.output, a.name, a.nn, A, res)


main()
