#!/usr/bin/env python3
"""Compatibility wrapper, kept so that old references keep working (C10 report, `docs/guide/`).

C10 wrote this file to run C5's `audit_reparse.py` after rewriting `Int.negSucc k` to `-(k+1)` IN MEMORY, because the original
reader died on constructor-form integers.  That reader has been repaired (2 Dec 2026, `docs/reports/repair_certificate_audit.md`):
`audit_reparse.py` now interprets `Int.negSucc n = -(n+1)` and `Int.ofNat n = n` itself, and it also covers the sparse data.
This wrapper therefore just forwards its arguments (`NAME=file` pairs included) to `audit_reparse.main`.

usage:  python3 -I scripts/audit_reparse_ctor.py [NAME=certs/file.txt ...]
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_reparse  # noqa: E402

if __name__ == "__main__":
    sys.exit(audit_reparse.main(sys.argv[1:]))
