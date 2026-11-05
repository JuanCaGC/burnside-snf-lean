#!/usr/bin/env python3
"""Task L6: generate the small certificate files used by SNFCert/Cert/TestTarget.lean (2 x 3 matrices).

Every file is a *valid* certificate (U A V = D, U Uinv = 1, V Vinv = 1, D diagonal) of a DIFFERENT matrix, so that the
tests show that a coherent certificate of another matrix is rejected when the user fixes the target.  The script checks
the identities itself with plain integer arithmetic.  UNTRUSTED helper: the Lean tests are the check.

usage: python3 scripts/cert_make_target_tests.py [OUTDIR]     (default SNFCert/Cert/testdata)
"""
import os
import sys

out = sys.argv[1] if len(sys.argv) > 1 else "SNFCert/Cert/testdata"


def mul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]


def ident(k):
    return [[int(i == j) for j in range(k)] for i in range(k)]


def cert(title, A, U, V, D, Ui, Vi):
    assert mul(mul(U, A), V) == D and mul(U, Ui) == ident(len(U)) and mul(V, Vi) == ident(len(V))
    assert all(D[i][j] == 0 for i in range(len(D)) for j in range(len(D[0])) if i != j)
    lines = [title]
    for k, M in (("A", A), ("U", U), ("V", V), ("D", D), ("Uinv", Ui), ("Vinv", Vi)):
        lines.append(f"{k} ({len(M)} x {len(M[0])})")
        lines += [" ".join(map(str, r)) for r in M]
    return "\n".join(lines) + "\n"


files = {
    # R = [[2,-6,-2],[0,6,0]] : Z^3 / rowspan = Z x Z/2 x Z/6
    "target_rect.txt": cert("R n=2; rectangular 2x3 test matrix",
                            [[2, -6, -2], [0, 6, 0]], [[1, 1], [0, 1]], [[1, 0, 1], [0, 1, 0], [0, 0, 1]],
                            [[2, 0, 0], [0, 6, 0]], [[1, -1], [0, 1]], [[1, 0, -1], [0, 1, 0], [0, 0, 1]]),
    # R with entry (0,2) changed from -2 to 0: a coherent certificate of ANOTHER matrix
    "target_rect_changed.txt": cert("R' n=2; R with entry (0,2) changed",
                                    [[2, -6, 0], [0, 6, 0]], ident(2), [[1, 3, 0], [0, 1, 0], [0, 0, 1]],
                                    [[2, 0, 0], [0, 6, 0]], ident(2), [[1, -3, 0], [0, 1, 0], [0, 0, 1]]),
    # a certificate of a completely different 2 x 3 matrix
    "target_rect_other.txt": cert("Z n=2; another 2x3 matrix",
                                  [[1, 0, 0], [0, 5, 0]], ident(2), ident(3), [[1, 0, 0], [0, 5, 0]], ident(2), ident(3)),
    # diag(2,3): a valid diagonalisation that is NOT a Smith form (2 does not divide 3)
    "target_diag23.txt": cert("diag n=2; diag(2,3), no divisibility chain",
                              [[2, 0], [0, 3]], ident(2), ident(2), [[2, 0], [0, 3]], ident(2), ident(2)),
    # diag(-2,4): a valid diagonalisation with a negative entry (2 | 4 but d_0 < 0): not a literal Smith form
    "target_diag_neg.txt": cert("diag n=2; diag(-2,4), negative entry",
                                [[-2, 0], [0, 4]], ident(2), ident(2), [[-2, 0], [0, 4]], ident(2), ident(2)),
    # diag(2,4): a Smith form (2 | 4)
    "target_diag24.txt": cert("diag n=2; diag(2,4), a Smith form",
                              [[2, 0], [0, 4]], ident(2), ident(2), [[2, 0], [0, 4]], ident(2), ident(2)),
}
os.makedirs(out, exist_ok=True)
for name, text in files.items():
    open(os.path.join(out, name), "w").write(text)
    print("wrote", os.path.join(out, name))
