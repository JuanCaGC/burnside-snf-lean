#!/usr/bin/env python3
"""Derive the negative golden files from the positive ones (tests/golden/S3.cert, S3.group).  Untrusted test fixtures.
usage: python3 tests/golden/make_negatives.py     (run from the repository root)"""
import re
from pathlib import Path

G = Path("tests/golden")
cert = (G / "S3.cert").read_text().split("\n")


def block(name):
    i = next(k for k, l in enumerate(cert) if l.startswith(name + " ("))
    r = int(re.match(r".*\((\d+) x", cert[i]).group(1))
    return i, r


def put(name, lines):
    (G / name).write_text("\n".join(lines) + ("\n" if lines[-1] != "" else ""))


# legacy format = same file without the version line
put("S3.legacy.cert", cert[1:])
# A tampered: first row, first entry
i, _ = block("A")
c = list(cert); r = c[i + 1].split(); r[0] = str(int(r[0]) + 1); c[i + 1] = " ".join(r)
put("bad_A.cert", c)
# U tampered (A untouched): U*A*V != D
i, _ = block("U")
c = list(cert); r = c[i + 1].split(); r[0] = str(int(r[0]) + 1); c[i + 1] = " ".join(r)
put("bad_U.cert", c)
# D tampered in the diagonal (claims torsion 3 instead of the true invariants)
i, _ = block("D")
c = list(cert); r = c[i + 1].split(); r[0] = "3"; c[i + 1] = " ".join(r)
put("bad_D.cert", c)
# truncated inside the U block
i, _ = block("U")
put("truncated.cert", cert[: i + 4])
# unsupported version
put("bad_version.cert", ["CERT 2"] + cert[1:])
# CERT 1 with the blocks out of order (V before U)
iu, ru = block("U"); iv, rv = block("V")
c = cert[:iu] + cert[iv:iv + 1 + rv] + cert[iu:iu + 1 + ru] + cert[iv + 1 + rv:]
put("bad_order.cert", c)
