#!/usr/bin/env python3
"""Coverage check for docs/guide/research/review_packet.md (task D1).

Documentation tool, UNTRUSTED (not part of the proof chain).  Run from the repository root:

    python3 scripts/review_packet_check.py

It (1) greps every line of SNFCert/**/*.lean containing the word REVIEW, (2) checks that the packet
mentions each of them as `SNFCert/...lean:LINE`, and (3) checks that every `SNFCert/...lean:LINE` in the
packet's coverage index (section 7) still points at a line that contains REVIEW (so a moved file is noticed).
Exit status 1 on any discrepancy.
"""
import glob
import re
import sys

PACKET = "docs/guide/research/review_packet.md"

hits = set()
for f in sorted(glob.glob("SNFCert/**/*.lean", recursive=True)):
    with open(f, encoding="utf-8") as fh:
        for i, line in enumerate(fh, 1):
            if "REVIEW" in line:
                hits.add((f, i))

text = open(PACKET, encoding="utf-8").read()
pat = re.compile(r"SNFCert/[\w/]+\.lean:(\d+)")
mentioned = {(m.group(0).rsplit(":", 1)[0], int(m.group(1))) for m in pat.finditer(text)}

missing = sorted(hits - mentioned)
# the coverage index is the table after the heading "## 7."
idx = text.split("## 7.", 1)[1].split("## 8.", 1)[0] if "## 7." in text else ""
index_refs = {(m.group(0).rsplit(":", 1)[0], int(m.group(1))) for m in pat.finditer(idx)}
stale = []
for (f, i) in sorted(index_refs):
    try:
        lines = open(f, encoding="utf-8").read().split("\n")
        if "REVIEW" not in lines[i - 1]:
            stale.append((f, i))
    except (OSError, IndexError):
        stale.append((f, i))
not_in_index = sorted(hits - index_refs)

print(f"lines with REVIEW under SNFCert/: {len(hits)}")
print(f"mentioned in the packet:          {len(hits & mentioned)}")
print(f"listed in the coverage index:     {len(hits & index_refs)}")
ok = True
if missing:
    ok = False
    print("NOT mentioned in the packet:", *[f"{f}:{i}" for f, i in missing], sep="\n  ")
if not_in_index:
    ok = False
    print("NOT in the coverage index (section 7):", *[f"{f}:{i}" for f, i in not_in_index], sep="\n  ")
if stale:
    ok = False
    print("index entries that no longer point at a REVIEW line:", *[f"{f}:{i}" for f, i in stale], sep="\n  ")
print("OK: 100% coverage" if ok else "FAIL")
sys.exit(0 if ok else 1)
