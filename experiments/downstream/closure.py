#!/usr/bin/env python3
"""Closure of SNFCert.* modules (and layers) reached from given roots; static `import` walk (reuses scripts/check_layers.py).
usage: python3 closure.py [Module ...]   (default: the downstream modules + SNFCert.Cert.Cmd + SNFCert.Lib.BCCert + SNFCert)
Also prints which of the repo's `.olean` files exist under <repo>/.lake/build (ground truth of what was compiled)."""
import sys, re
from pathlib import Path
HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(REPO / "scripts"))
import check_layers as cl

mods = cl.all_modules()
layer_of = {}
for name, globs in cl.load_layers():
    for g in globs:
        for m in mods:
            if m != "SNFCert" and cl.glob_matches(g, m):
                layer_of.setdefault(m, name)
layer_of["SNFCert"] = "SNFCert(aggregate)"

def closure(root):
    seen, st = set(), [root]
    while st:
        m = st.pop()
        if m in seen or m not in mods:
            continue
        seen.add(m)
        st += cl.imports_of(mods[m])
    return seen

def local_imports(f):
    return [m.group(1) for l in f.read_text().splitlines()
            if (m := re.match(r"\s*import\s+(SNFCert[\w.]*)\s*$", l))]

def report(label, seen):
    by = {}
    for m in seen:
        by[layer_of.get(m, "?")] = by.get(layer_of.get(m, "?"), 0) + 1
    print(f"{label:34s} {len(seen):4d} SNFCert modules  " + ", ".join(f"{k}={v}" for k, v in sorted(by.items())))

if __name__ == "__main__":
    check = "--assert-light" in sys.argv
    roots = [a for a in sys.argv[1:] if not a.startswith("--")]
    if not roots:
        for f in sorted((HERE / "Downstream").glob("*.lean")):
            seen = set()
            for r in local_imports(f):
                seen |= closure(r)
            report("downstream " + f.name, seen)
        for r in ["SNFCert.Cert.Cmd", "SNFCert.Lib.BCCert", "SNFCert.Lib.BCGeneric", "SNFCert.Lib.GroupTab", "SNFCert"]:
            report("import " + r, closure(r))
    else:
        for r in roots:
            report("import " + r, closure(r))
    built = {".".join(p.relative_to(REPO / ".lake/build/lib/lean").with_suffix("").parts)
             for p in (REPO / ".lake/build/lib/lean").rglob("*.olean")} if (REPO / ".lake/build/lib/lean").exists() else set()
    built = {b for b in built if b.startswith("SNFCert")}
    bad = sorted(m for m in built if layer_of.get(m) in ("SNFCertExamples", "SNFCertResearch", "SNFCertScale", "SNFCertAudit"))
    print(f"compiled .olean of SNFCert.* under the repo's .lake/build: {len(built)}; in Examples/Research/Scale/Audit: {len(bad)} {bad[:5]}")
    if check:   # the downstream project must only reach Core / Pres / BC
        seen = set()
        for f in sorted((HERE / "Downstream").glob("*.lean")):
            for r in local_imports(f):
                seen |= closure(r)
        heavy = sorted(m for m in seen if layer_of.get(m) not in ("SNFCertCore", "SNFCertPres", "SNFCertBC"))
        print("ASSERT downstream closure only in Core/Pres/BC:", "OK" if not heavy else f"FAIL {heavy}")
        sys.exit(1 if heavy else 0)
