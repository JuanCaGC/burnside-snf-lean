#!/usr/bin/env python3
"""UNTRUSTED (task R9): read the literal `rowsL` (the `out<g>` defs) and the symbol count from a staged directory
SNFCert/BC/StageF/<GROUP>/ and write the relation matrix as text (first line `m n`, then m dense rows) for scripts/snf_py.py.
Lean re-checks everything downstream (`rowsAgree` against the staged list)."""
import re, sys
d = sys.argv[1].rstrip("/")
cov = open(f"{d}/CoverLits.lean").read()
n = int(re.search(r"theorem symbols_length : symsAll\.length = (\d+)", open(f"{d}/SymThm.lean").read()).group(1))
ng = len(re.findall(r"^def out\d+ :", cov, re.M))
rows = []
def val(kind, k):
    k = int(k)
    return k if kind == "ofNat" else -(k + 1)
for g in range(ng):
    m = re.search(rf"^def out{g} : List SparseRow :=\n(.*?)(?=^def |\Z)", cov, re.M | re.S)
    for rm in re.finditer(r"\[\((?:[^\[\]])*\)\]", m.group(1)):
        r = [0] * n
        for c, kind, k in re.findall(r"\((\d+), Int\.(ofNat|negSucc) (\d+)\)", rm.group(0)):
            r[int(c)] += val(kind, k)
        rows.append(r)
out = open(sys.argv[2], "w")
out.write(f"{len(rows)} {n}\n")
for r in rows: out.write(" ".join(map(str, r)) + "\n")
print(f"{d}: {len(rows)} rows x {n} columns", file=sys.stderr)
