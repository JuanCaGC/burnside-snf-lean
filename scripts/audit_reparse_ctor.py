#!/usr/bin/env python3
"""C10: run C5's independent re-parse (`scripts/audit_reparse.py`) on the dense data files written by the R1 exporter option
`--ctor` (negative entries `-k` are written `Int.negSucc (k-1)`).

Why this file exists: `audit_reparse.py` parses entries with `int(x)` and therefore crashes with
`ValueError: invalid literal for int() with base 10: 'Int.negSucc'` on the committed `SNFCert/Data/Snf.lean` and
`SNFCert/Data/C2S3.lean` (since R1).  C5's script is left untouched; this wrapper rewrites `Int.negSucc k` to `-(k+1)`
(the definition of the constructor, `Int.negSucc k = -(k+1)`) in memory and then calls the original `main`.

usage:  python3 -I scripts/audit_reparse_ctor.py S3=certs/snf_certificates.txt S4=certs/snf_certificates.txt \
            C2xS3=certs/c2s3_certificate.txt
(`NAME=file` pairs as for `audit_reparse.py`; without pairs only the algebraic checks on the Lean data are run).
"""
import re
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_reparse as A  # noqa: E402

_orig = A.lean_namespaces


def _patched(path):
    txt = Path(path).read_text()
    txt = re.sub(r"Int\.negSucc (\d+)", lambda m: str(-int(m.group(1)) - 1), txt)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tmp:
        tmp.write(txt)
        name = tmp.name
    try:
        return _orig(name)
    finally:
        Path(name).unlink()


A.lean_namespaces = _patched

if __name__ == "__main__":
    sys.exit(A.main(sys.argv[1:]))
