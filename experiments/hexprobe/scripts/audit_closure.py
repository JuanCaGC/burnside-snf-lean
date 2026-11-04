#!/usr/bin/env python3
"""Hygiene grep audit of the import closure of HexSmithTheory (vendored hex-dev subset).
usage: audit_closure.py > logs/audit.txt"""
import re, os, sys
V = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "vendor", "hex-dev")
seen, todo = {}, ["HexSmithTheory"]
while todo:
    mod = todo.pop()
    if mod in seen: continue
    p = os.path.join(V, mod.replace(".", "/") + ".lean")
    if not os.path.exists(p):
        seen[mod] = None; continue          # Mathlib / Std / Lean / Batteries
    seen[mod] = p
    for ln in open(p):
        m = re.match(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)", ln)
        if m: todo.append(m.group(1))
files = sorted(p for p in seen.values() if p)
ext = sorted(k for k, p in seen.items() if p is None)
print(f"closure of HexSmithTheory: {len(files)} vendored modules, {sum(len(open(f).readlines()) for f in files)} lines; "
      f"{len(ext)} external modules (Mathlib/Batteries/Std/Lean/Init)")
libs = sorted({k.split('.')[0] for k, p in seen.items() if p})
print("libraries:", " ".join(libs))
pats = {"sorry": r"\bsorry\b", "native_decide": r"native_decide", "axiom": r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*axiom\b",
        "unsafe": r"\bunsafe\b", "implemented_by": r"implemented_by", "extern": r"@\[[^\]]*\bextern\b",
        "partial": r"\bpartial\b", "opaque": r"^\s*(?:private\s+)?opaque\b", "Classical.choice/ofReduceBool": r"ofReduceBool|trustCompiler",
        "set_option debug/ unsafe": r"set_option\s+(?:debug|allowUnsafeReducibility)"}
for k, pat in pats.items():
    hits = []
    for f in files:
        for i, ln in enumerate(open(f), 1):
            code = ln.split("--")[0]
            if re.search(pat, code):
                hits.append(f"{os.path.relpath(f, V)}:{i}: {ln.strip()[:110]}")
    print(f"\n## {k}: {len(hits)} hit(s) (comment tails after `--` ignored; docstring lines may still match)")
    for h in hits: print("  ", h)
