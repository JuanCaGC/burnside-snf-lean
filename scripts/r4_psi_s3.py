#!/usr/bin/env python3
"""R4 step 5: the paper's Psi on the 11 symbols of SC_2(S3), and an explicit isomorphism certificate
between the group presented by the model matrix A1 (26 x 11, `certs/bc_model_s3_n2.txt`, rows =
`relationRows` of `BCModel 2 s3E`) and the group presented by Julia's Theorem 5.2 matrix A2
(10 x 7, `S_3` block of `certs/snf_certificates.txt`).

Certificate (see SNFCert/Roadmap/PresentedIso.lean):  Q (11x7), R (7x11), P1 (26x10), P2 (10x26),
M (7x10), N (11x26) with
   A1 Q = P1 A2,   A2 R = P2 A1,   R Q = 1 + M A2,   Q R = 1 + N A1.
Q = the map induced by Psi followed by "send a symbol to the representative of its conjugacy class
of pair (H,Y)" (zero padding is implicit: length-r symbols are the columns with n-r zeros).

Untrusted producer: Lean re-checks everything (`SNFCert/Roadmap/PsiS3.lean`).  Standard library only.
  python3 -I scripts/r4_psi_s3.py            # prints the analysis and verifies in Python
  python3 -I scripts/r4_psi_s3.py --lean     # also writes SNFCert/Roadmap/PsiS3Data.lean
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def read_blocks(path, start_marker=None):
    lines = Path(path).read_text().splitlines()
    i0 = 0
    if start_marker:
        i0 = next(i for i, l in enumerate(lines) if l.startswith(start_marker))
    out = {}
    i = i0 + 1
    while i < len(lines):
        l = lines[i]
        parts = l.split()
        if len(parts) == 4 and parts[1].startswith("(") and parts[3].endswith(")") and parts[0] in (
                "A", "U", "V", "D", "Uinv", "Vinv"):
            name = parts[0]
            m, n = int(parts[1][1:]), int(parts[3][:-1])
            if name in out:
                break  # next group's block
            out[name] = [list(map(int, lines[i + 1 + k].split())) for k in range(m)]
            i += 1 + m
        else:
            if out and not l.strip():
                i += 1
                continue
            if out and l.strip() and not l[0].isdigit() and l[0] != '-':
                break
            i += 1
    return out


def matmul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]


def solve_rows(cert, B):
    """Integer Y with Y * A = B (rows of B in the row span of A), via U A V = D."""
    A, U, V, D = cert["A"], cert["U"], cert["V"], cert["D"]
    m, n = len(A), len(A[0])
    BV = matmul(B, V)  # (k x n)
    Z = []
    for row in BV:
        z = [0] * m
        for j in range(n):
            d = D[j][j] if j < m else 0
            if d == 0:
                assert row[j] == 0, "row not in the row span"
            else:
                assert row[j] % d == 0, "row not in the row span (divisibility)"
                z[j] = row[j] // d
        Z.append(z)
    return matmul(Z, U)  # Y = Z U  (since A = Uinv D Vinv)


def ident(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def sub(X, Y):
    return [[a - b for a, b in zip(r, s)] for r, s in zip(X, Y)]


def main():
    c1 = read_blocks(ROOT / "certs/bc_model_s3_n2.txt")  # model matrix + its SNF certificate
    c2 = read_blocks(ROOT / "certs/snf_certificates.txt", "S_3 n=2")  # Julia, Theorem 5.2
    A1, A2 = c1["A"], c2["A"]
    assert len(A1) == 26 and len(A1[0]) == 11 and len(A2) == 10 and len(A2[0]) == 7

    # ---- the 11 symbols (order of Lean's `s3E.tab.symbols 2`, read off the rows of A1; see report):
    # x0,x2,x9  : (C2_i, C2_i, (b))        r=1, the three conjugate subgroups of order 2
    # x1,x3,x10 : (C2_i, C2_i, (b,b))      r=2
    # x4=(2) x5=(4) : C3, r=1 (characters of C3 as values mod 6);  x6=(2,2) x7=(2,4) x8=(4,4): C3, r=2
    # Julia's 7 columns: c0=(0,1) c1=(1,1) of B_2(C2);  c2=(0,1) c3=(0,2) c4=(1,1) c5=(1,2) c6=(2,2) of B_2(C3)
    names = {0: "C2a (b)", 1: "C2a (b,b)", 2: "C2b (b)", 3: "C2b (b,b)", 4: "C3 (2)", 5: "C3 (4)",
             6: "C3 (2,2)", 7: "C3 (2,4)", 8: "C3 (4,4)", 9: "C2c (b)", 10: "C2c (b,b)"}
    # Psi on a symbol (H,Y,beta): sum over H' <= H with beta|H' zero-free, H' != 1.  In S3 every abelian
    # subgroup has prime order, so the only such H' is H itself: Psi = identity on the 11 symbols.
    rep = {0: 0, 2: 0, 9: 0, 1: 1, 3: 1, 10: 1, 4: 2, 5: 3, 6: 4, 7: 5, 8: 6}
    Q = [[1 if rep[i] == j else 0 for j in range(7)] for i in range(11)]
    sec = {0: 0, 1: 1, 2: 4, 3: 5, 4: 6, 5: 7, 6: 8}  # column of Julia -> symbol (a section of Q)
    R = [[1 if sec[i] == j else 0 for j in range(11)] for i in range(7)]

    A1Q = matmul(A1, Q)
    P1 = solve_rows(c2, A1Q)
    A2R = matmul(A2, R)
    P2 = solve_rows(c1, A2R)
    RQ = matmul(R, Q)
    M = solve_rows(c2, sub(RQ, ident(7)))
    QR = matmul(Q, R)
    N = solve_rows(c1, sub(QR, ident(11)))
    assert matmul(A1, Q) == matmul(P1, A2)
    assert matmul(A2, R) == matmul(P2, A1)
    assert RQ == [[a + b for a, b in zip(r, s)] for r, s in zip(ident(7), matmul(M, A2))]
    assert QR == [[a + b for a, b in zip(r, s)] for r, s in zip(ident(11), matmul(N, A1))]
    print("Psi on SC_2(S3): identity on the 11 symbols (every abelian subgroup of S3 has prime order,")
    print("  so the only H' <= H with H' != 1 is H itself; Theta_2 is also 0: H-bar = ker(b1-b2) = 1).")
    print("Q (symbol -> Julia column):", {names[i]: rep[i] for i in range(11)})
    print("rank/entries: |P1|max =", max(abs(x) for r in P1 for x in r), " |P2|max =",
          max(abs(x) for r in P2 for x in r), " |M|max =", max(abs(x) for r in M for x in r),
          " |N|max =", max(abs(x) for r in N for x in r))
    print("verified in Python: A1 Q = P1 A2, A2 R = P2 A1, R Q = 1 + M A2, Q R = 1 + N A1")

    if "--lean" in sys.argv:
        def lit(X):
            return "[" + ",\n  ".join("[" + ", ".join(str(x) for x in r) + "]" for r in X) + "]"
        out = ["-- GENERATED by scripts/r4_psi_s3.py (untrusted producer) -- do not edit.",
               "import Mathlib", "",
               "/-! Certificate data for the explicit isomorphism between the group presented by the model",
               "matrix of `BCModel 2 s3E` (26 x 11) and Julia's Theorem 5.2 matrix (10 x 7).  See",
               "`SNFCert/Roadmap/PsiS3.lean` for the statements checked by the kernel. -/", "",
               "namespace SNFCert.Roadmap.PsiS3Data", ""]
        for nm, X in (("Q", Q), ("R", R), ("P1", P1), ("P2", P2), ("M", M), ("N", N)):
            out += [f"def {nm} : List (List Int) :=", "  " + lit(X), ""]
        out += ["end SNFCert.Roadmap.PsiS3Data", ""]
        (ROOT / "SNFCert/Roadmap/PsiS3Data.lean").write_text("\n".join(out))
        print("wrote SNFCert/Roadmap/PsiS3Data.lean")


if __name__ == "__main__":
    main()
