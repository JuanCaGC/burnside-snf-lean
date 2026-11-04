#!/usr/bin/env python3
"""C5 audit: independent re-parse of `SNFCert/Data/*.lean` and of `certs/*.txt`.

Deliberately does NOT import or reuse anything from `export_snf.py` (different parser, different
data structures), so a bug in the exporter cannot hide itself here.

For every Lean namespace `SNFCert.Data.X` it
  1. extracts the six `def NAME : List (List Int) := [[...],...]` literals with a regex over the raw text,
  2. checks shapes (A m x n, U m x m, V n x n, D m x n, Uinv m x m, Vinv n x n) and that the generated
     `mA`/`nA` constants agree,
  3. re-checks U*A*V = D, U*Uinv = I, V*Vinv = I, D diagonal in exact integer arithmetic,
  4. compares each matrix with the matching block of a certs/*.txt file (if one is given), also testing
     that the transpose / row-reversed / column-reversed matrix would NOT match (so the test has teeth),
  5. prints the invariants read off diag(D) (zeros, |d|>1).

usage: audit_reparse.py [--cert NAME=certs/file.txt ...]   (NAME is the Lean namespace suffix, e.g. C2xS3)
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


# ---------------------------------------------------------------- Lean side
def lean_namespaces(path):
    txt = Path(path).read_text()
    out = {}
    for m in re.finditer(r"namespace SNFCert\.Data\.(\w+)(.*?)end SNFCert\.Data\.\1", txt, re.S):
        name, body = m.group(1), m.group(2)
        mats, consts = {}, {}
        for d in re.finditer(r"def (\w+) : List \(List Int\) :=\s*(\[.*?\])\s*(?=\n\s*\n|\n/--|\Z)", body, re.S):
            rows = re.findall(r"\[([^\[\]]*)\]", d.group(2)[1:-1])
            mats[d.group(1)] = [[int(x) for x in r.replace(",", " ").split()] for r in rows]
        for c in re.finditer(r"def (mA|nA) : Nat := (\d+)", body):
            consts[c.group(1)] = int(c.group(2))
        out[name] = (mats, consts)
    return out


# ---------------------------------------------------------------- certs side
def cert_blocks(path):
    """Own tiny parser: a header line `X (r x c)` is followed by r numeric lines."""
    lines = Path(path).read_text().splitlines()
    blocks, cur, i = [], None, 0
    while i < len(lines):
        h = re.match(r"^(A|U|V|D|Uinv|Vinv) \((\d+) x (\d+)\)\s*$", lines[i])
        if h:
            r = int(h.group(2))
            cur[h.group(1)] = [list(map(int, l.split())) for l in lines[i + 1:i + 1 + r]]
            i += r + 1
        else:
            cur = {"_title": lines[i]}
            blocks.append(cur)
            i += 1
    return blocks


# ---------------------------------------------------------------- arithmetic
def mul(X, Y):
    Yt = list(zip(*Y))
    return [[sum(a * b for a, b in zip(r, c)) for c in Yt] for r in X]


def eye(k):
    return [[int(i == j) for j in range(k)] for i in range(k)]


def transpose(M):
    return [list(r) for r in zip(*M)]


def check_ns(name, mats, consts):
    ok = True
    m, n = len(mats["A"]), len(mats["A"][0])
    want = {"A": (m, n), "U": (m, m), "V": (n, n), "D": (m, n), "Uinv": (m, m), "Vinv": (n, n)}
    for k, (r, c) in want.items():
        got = (len(mats[k]), {len(x) for x in mats[k]})
        if got != (r, {c}):
            print(f"  [FAIL] shape {k}: {got} != {(r, c)}")
            ok = False
    if consts and (consts.get("mA"), consts.get("nA")) != (m, n):
        print(f"  [FAIL] mA/nA {consts} != {(m, n)}")
        ok = False
    ok &= mul(mul(mats["U"], mats["A"]), mats["V"]) == mats["D"]
    ok &= mul(mats["U"], mats["Uinv"]) == eye(m)
    ok &= mul(mats["Uinv"], mats["U"]) == eye(m)
    ok &= mul(mats["V"], mats["Vinv"]) == eye(n)
    ok &= mul(mats["Vinv"], mats["V"]) == eye(n)
    ok &= all(mats["D"][i][j] == 0 for i in range(m) for j in range(n) if i != j)
    diag = [mats["D"][j][j] if j < m else 0 for j in range(n)]
    free = sum(1 for d in diag if d == 0)
    tors = [abs(d) for d in diag if abs(d) > 1]
    chain = all(diag[j + 1] % diag[j] == 0 if diag[j] != 0 else diag[j + 1] == 0 for j in range(n - 1))
    dens = sum(1 for M in (mats["A"],) for r in M for x in r if x) / (m * n)
    print(f"  shape A={m}x{n}; UAV=D, UUinv=I, VVinv=I (both sides), D diagonal: {'OK' if ok else 'FAIL'};"
          f" free rank {free}; torsion {tors}; chain {chain}; density(A)={dens:.3f}")
    return ok


def main(argv):
    certs = dict(a.split("=", 1) for a in argv if "=" in a)
    allok = True
    for f in sorted((ROOT / "SNFCert" / "Data").glob("*.lean")):
        for name, (mats, consts) in lean_namespaces(f).items():
            print(f"{f.name}: namespace {name}  defs={sorted(mats)} consts={consts}")
            if sorted(mats) != sorted(["A", "U", "V", "D", "Uinv", "Vinv"]):
                print("  [FAIL] unexpected def set"); allok = False; continue
            allok &= check_ns(name, mats, consts)
            if name in certs:
                blocks = cert_blocks(ROOT / certs[name])
                print(f"  vs {certs[name]}: {len(blocks)} title block(s)")
                good = [b for b in blocks if b["A"] == mats["A"]]
                if len(good) != 1:
                    print(f"  [FAIL] {len(good)} matching blocks"); allok = False; continue
                b = good[0]
                for k in ("A", "U", "V", "D", "Uinv", "Vinv"):
                    same = b[k] == mats[k]
                    # teeth: would the test notice a transposition / reversal?
                    ts = []
                    M = mats[k]
                    for lab, T in (("transpose", transpose(M)), ("rowrev", M[::-1]),
                                   ("colrev", [r[::-1] for r in M])):
                        if T != M:
                            ts.append(lab)
                    print(f"    {k}: {'identical' if same else 'DIFFERENT'}"
                          f"  (distinguishable from: {','.join(ts) or 'nothing (symmetric)'})")
                    allok &= same
    print("ALL OK" if allok else "PROBLEMS FOUND")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
