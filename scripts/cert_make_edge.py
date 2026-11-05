#!/usr/bin/env python3
"""Generate SNFCert/Cert/testdata/edge_*.txt (task A5): format edge cases for `#snf_cert`.
Everything here is test data only; the expected messages are pinned in SNFCert/Cert/TestEdge.lean."""
import os
OUT = os.path.join(os.path.dirname(__file__), "..", "SNFCert", "Cert", "testdata")

def mat(name, rows, r, c, sep=" "):
    return [f"{name} ({r} x {c})"] + [sep.join(str(x) for x in row) for row in rows]

def cert(title, A, U, V, D, Ui, Vi, dims, sep=" "):
    m, n = dims
    L = [title]
    L += mat("A", A, m, n, sep) + mat("U", U, m, m, sep) + mat("V", V, n, n, sep)
    L += mat("D", D, m, n, sep) + mat("Uinv", Ui, m, m, sep) + mat("Vinv", Vi, n, n, sep)
    return L

I2 = [[1, 0], [0, 1]]
D23 = [[2, 0], [0, 3]]
def diag23(title="E n=2; diag(2,3)", **kw):
    A = kw.get("A", D23); D = kw.get("D", D23)
    return cert(title, A, I2, I2, D, I2, I2, (2, 2), kw.get("sep", " "))

def w(name, lines, eol="\n", final=True):
    with open(os.path.join(OUT, name), "w", encoding="utf-8", newline="") as f:
        f.write(eol.join(lines) + (eol if final else ""))

w("edge_ok.txt", diag23())
w("edge_tabs.txt", diag23(sep="\t"))
w("edge_crlf.txt", diag23(), eol="\r\n")
w("edge_nofinal_newline.txt", diag23(), final=False)
w("edge_plus.txt", diag23(A=[["+2", 0], [0, 3]]))
w("edge_negzero.txt", diag23(A=[["2", "-0"], ["-0", "3"]], D=[["2", "-0"], ["-0", "3"]]))
w("edge_leading_zeros.txt", diag23(A=[["0002", "00"], ["00", "0003"]], D=[["0002", "00"], ["00", "0003"]]))
w("edge_unicode_minus.txt", diag23(A=[["−2", 0], [0, 3]]))
w("edge_nbsp.txt", [" ".join(["x"])] and
  [l.replace("2 0", "2 0") for l in diag23()])
big = 10**100 + 7   # 101 digits
w("edge_bigint.txt", cert("B n=1; 101-digit entry", [[big]], [[1]], [[1]], [[big]], [[1]], [[1]], (1, 1)))
w("edge_title_lie.txt", diag23(title="S_999 n=999; this is not S_999"))
# two blocks: the first valid, the second corrupted (D wrong); selecting the first must succeed and list the second
bad = diag23(title="Bad n=2; corrupted second block", D=[[2, 0], [0, 5]])
w("edge_unselected_bad.txt", diag23(title="Good n=2; first") + bad)
# zero dimensions
w("edge_zero_rows.txt", cert("Z n=2; 0 x 2", [], [], I2, [], [], I2, (0, 2)))
w("edge_zero_cols.txt", cert("Z n=0; 2 x 0", [[], []], I2, [], [[], []], I2, [], (2, 0)))
w("edge_zero_both.txt", cert("Z n=0; 0 x 0", [], [], [], [], [], [], (0, 0)))
