#!/usr/bin/env python3
"""Differential test (task C2, Step C): symbols enumerated by the Lean model vs. the oracle written by
the independent Julia implementation (`certs/oracle/direct_symbols_*.txt`).

usage: compare_symbols.py LEAN_OUTPUT ORACLE [EXPECTED_COUNT]

Both files: one symbol per line `H=... | Y=... | B=...`; lines starting with '#' are comments.
Exit code 0 iff the two multisets of lines are equal (so duplicates also count) and, if given, the
number of symbols equals EXPECTED_COUNT and the `symbols=N` of the oracle header.
"""
import re
import sys
from collections import Counter


def read(path):
    lines = [ln.rstrip("\n") for ln in open(path) if ln.strip()]
    header = " ".join(ln for ln in lines if ln.startswith("#"))
    body = [ln for ln in lines if not ln.startswith("#")]
    return header, body


def main():
    lean_path, oracle_path = sys.argv[1], sys.argv[2]
    expected = int(sys.argv[3]) if len(sys.argv) > 3 else None
    _, ours = read(lean_path)
    hdr, theirs = read(oracle_path)
    ok = True
    m = re.search(r"symbols=(\d+)", hdr)
    if m and int(m.group(1)) != len(theirs):
        print(f"oracle header says {m.group(1)} symbols but file has {len(theirs)}"); ok = False
    if expected is not None and len(ours) != expected:
        print(f"expected {expected} symbols, Lean produced {len(ours)}"); ok = False
    a, b = Counter(ours), Counter(theirs)
    only_lean, only_oracle = a - b, b - a
    if only_lean or only_oracle:
        ok = False
        print(f"MISMATCH: {sum(only_lean.values())} only in Lean, {sum(only_oracle.values())} only in oracle")
        for ln in list(only_lean)[:10]: print("  Lean  :", ln)
        for ln in list(only_oracle)[:10]: print("  Oracle:", ln)
    print(f"{'OK  ' if ok else 'FAIL'} Lean={len(ours)} oracle={len(theirs)}  ({lean_path} vs {oracle_path})")
    sys.exit(0 if ok else 1)


main()
