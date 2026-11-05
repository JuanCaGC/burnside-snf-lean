#!/usr/bin/env python3
"""Task L1: generate the small corrupted certificate files used by SNFCert/Cert/TestNegative.lean.

Source: the S_3 block of certs/snf_certificates.txt (10 x 7).  Every output differs from `s3.txt` (the same block
with explicit Uinv/Vinv) in exactly the way its name says.  UNTRUSTED helper: the Lean tests state what error each
file must produce.

usage: python3 scripts/cert_make_negatives.py [OUTDIR]     (default SNFCert/Cert/testdata)
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import export_snf  # noqa: E402

out = sys.argv[1] if len(sys.argv) > 1 else "SNFCert/Cert/testdata"
os.makedirs(out, exist_ok=True)
title, mats = export_snf.parse("certs/snf_certificates.txt")[0]
assert title.startswith("S_3")
for X in ("U", "V"):
    mats[X + "inv"] = export_snf.inverse(mats[X])


def render(mats, order=("A", "U", "V", "D", "Uinv", "Vinv"), t=title, hdr=None):
    lines = [t]
    for k in order:
        if k not in mats:
            continue
        M = mats[k]
        h = (hdr or {}).get(k, f"{k} ({len(M)} x {len(M[0])})")
        lines.append(h)
        lines += [" ".join(map(str, r)) for r in M]
    return "\n".join(lines) + "\n"


def write(name, text):
    open(os.path.join(out, name), "w").write(text)


def mutate(key, i, j, delta):
    m2 = {k: [r[:] for r in M] for k, M in mats.items()}
    m2[key][i][j] += delta
    return m2


write("s3.txt", render(mats))
write("s3_noinv.txt", render({k: v for k, v in mats.items() if k not in ("Uinv", "Vinv")}))
write("s3_badU.txt", render(mutate("U", 3, 3, 1)))             # U + e_33: U A V != D
write("s3_badA.txt", render(mutate("A", 0, 0, 1)))             # A + e_00
write("s3_badD_diag.txt", render(mutate("D", 6, 6, 1)))        # claims Z/3 instead of Z/2
write("s3_badD_off.txt", render(mutate("D", 0, 1, 1)))         # D not diagonal
write("s3_badUinv.txt", render(mutate("Uinv", 0, 0, 1)))       # U Uinv != 1
write("s3_badVinv.txt", render(mutate("Vinv", 2, 3, 1)))       # V Vinv != 1
# a *consistent* non-diagonal certificate: D' = D + e_01, A' = Uinv D' Vinv, so U A' V = D' holds exactly and
# the only thing wrong is that D' is not diagonal
def mm(X, Y):
    return [[sum(a * b for a, b in zip(r, c)) for c in zip(*Y)] for r in X]
D2 = [r[:] for r in mats["D"]]
D2[0][1] += 1
A2 = mm(mm(mats["Uinv"], D2), mats["Vinv"])
write("s3_nondiag_consistent.txt", render({**mats, "A": A2, "D": D2}))
# noinv + a U that is not unimodular (row 0 doubled): Uinv absent => cannot be computed
nu = {k: [r[:] for r in M] for k, M in mats.items() if k not in ("Uinv", "Vinv")}
nu["U"][0] = [2 * x for x in nu["U"][0]]
write("s3_nonunimodular.txt", render(nu))
# structure errors
full = render(mats).splitlines()
iV = full.index("V (7 x 7)")
write("s3_trunc_block.txt", "\n".join(full[:iV + 4]) + "\n")                      # file ends inside V
write("s3_trunc_rows.txt", "\n".join(full[:iV] + full[iV:iV + 4] + full[iV + 8:]) + "\n")   # V has 3 rows then next header
write("s3_hdr_cols.txt", render(mats, hdr={"A": "A (10 x 8)"}))
write("s3_hdr_rows.txt", render(mats, hdr={"A": "A (9 x 7)"}))
write("s3_hdr_shape.txt", render({**mats, "U": mats["U"][:9] and [r[:9] for r in mats["U"][:9]]}))   # U is 9 x 9, A is 10 x 7
write("s3_dup.txt", render(mats) + "A (1 x 1)\n1\n")
write("s3_missingD.txt", render({k: v for k, v in mats.items() if k != "D"}))
write("s3_nonint.txt", render(mats).replace("-1 1 0 0 0 0 0\n", "-1 x 0 0 0 0 0\n", 1))
write("s3_blankline.txt", render(mats).replace("\nU (10 x 10)", "\n\nU (10 x 10)", 1))
write("s3_notitle.txt", "\n".join(full[1:]) + "\n")
write("s3_two_blocks.txt", render(mats) + render(mats, t="S_3b n=2; copy"))
write("empty.txt", "")
print("wrote", len(os.listdir(out)), "files to", out)
