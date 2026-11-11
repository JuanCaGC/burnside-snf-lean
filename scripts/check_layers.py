#!/usr/bin/env python3
"""Import-direction check for the SNFCert library layers (docs/design/library.md §4).

Source of truth for "which module belongs to which layer": the `[[lean_lib]]` tables of
`lakefile.toml` (the aggregate lib `SNFCert` is ignored).  Source of truth for imports: the
`import SNFCert.*` lines of every `SNFCert/**/*.lean` file (and `SNFCert.lean`).

Allowed dependencies (a layer may import only the layers listed):

    SNFCertCore      -> Core
    SNFCertPres      -> Core, Pres
    SNFCertBC        -> Core, Pres, BC
    SNFCertScale     -> Core, Pres, BC, Scale
    SNFCertExamples  -> Core, Pres, BC, Examples
    SNFCertResearch  -> Core, Pres, BC, Scale, Examples, Research
    SNFCertAudit     -> everything
    SNFCertCertTests, SNFCertCertTestsLarge, SNFCertBCCmdTests, SNFCertCrossMore (A3/B7: modules that read data files) -> everything

Known, already-reported violations live in `scripts/layers_known.txt` (one `Importer -> Imported`
per line).  The check FAILS on any violation that is not listed there, on any `.lean` module that no
layer claims, and on any stale entry of the known list; `--strict` also fails on the known ones.
This script never edits Lean files.

usage: python3 scripts/check_layers.py [--strict] [--graph]
"""
import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AGGREGATE = "SNFCert"
TEST_AGGREGATE = "SNFCertTests"   # root `SNFCertTests.lean`: the tests; the library root must not import any of them
ALLOWED = {
    "SNFCertCore": {"SNFCertCore"},
    "SNFCertPres": {"SNFCertCore", "SNFCertPres"},
    "SNFCertBC": {"SNFCertCore", "SNFCertPres", "SNFCertBC"},
    "SNFCertScale": {"SNFCertCore", "SNFCertPres", "SNFCertBC", "SNFCertScale"},
    "SNFCertExamples": {"SNFCertCore", "SNFCertPres", "SNFCertBC", "SNFCertExamples"},
    "SNFCertResearch": {"SNFCertCore", "SNFCertPres", "SNFCertBC", "SNFCertScale",
                        "SNFCertExamples", "SNFCertResearch"},
    "SNFCertDpCerts": {"SNFCertCore", "SNFCertPres", "SNFCertBC", "SNFCertExamples", "SNFCertDpCerts"},   # task Dp-certs
    "SNFCertAbstractExamples": {"SNFCertCore", "SNFCertPres", "SNFCertBC", "SNFCertScale", "SNFCertExamples"},   # bridge + model theorems
    "SNFCertAudit": None,  # may import anything
    "SNFCertCertTests": None, "SNFCertCertTestsLarge": None, "SNFCertBCCmdTests": None, "SNFCertCrossMore": None,   # A3: test libs, like Audit
}


def glob_matches(glob: str, mod: str) -> bool:
    if glob.endswith(".+"):
        base = glob[:-2]
        return mod == base or mod.startswith(base + ".")
    if glob.endswith(".*"):
        return mod.startswith(glob[:-2] + ".")
    return mod == glob


def load_layers():
    cfg = tomllib.loads((ROOT / "lakefile.toml").read_text())
    libs = []
    for lib in cfg.get("lean_lib", []):
        if lib["name"] in (AGGREGATE, TEST_AGGREGATE):
            continue
        libs.append((lib["name"], lib.get("globs", lib.get("roots", [lib["name"]]))))
    return libs


def all_modules():
    mods = {}
    for p in sorted((ROOT / "SNFCert").rglob("*.lean")):
        mods[".".join(p.relative_to(ROOT).with_suffix("").parts)] = p
    mods["SNFCert"] = ROOT / "SNFCert.lean"
    return mods


def imports_of(path: Path):
    out = []
    for line in path.read_text().splitlines():
        m = re.match(r"\s*import\s+(SNFCert(?:\.[\w.]+)?)\s*$", line)
        if m:
            out.append(m.group(1))
    return out


def main():
    strict = "--strict" in sys.argv
    libs = load_layers()
    mods = all_modules()
    layer_of, problems = {}, []
    # An exact-module glob wins over a directory glob (`A.+`) of another lib (A3: Thm52Cross & co. live in Examples although
    # `SNFCert.Roadmap.+` of Scale also matches them; Lake allows overlapping libraries).  Two EXACT claims, or two `.+`
    # claims, of different libs are still an error.
    exact_claim = {}
    for exact_pass in (True, False):
        for name, globs in libs:
            for g in globs:
                is_dir = g.endswith(".+") or g.endswith(".*")
                if is_dir == exact_pass:
                    continue
                hit = [m for m in mods if m != "SNFCert" and glob_matches(g, m)]
                if not hit:
                    problems.append(f"glob {g!r} of {name} matches no module")
                for m in hit:
                    if exact_pass:
                        if m in layer_of and layer_of[m] != name:
                            problems.append(f"{m} is claimed by both {layer_of[m]} and {name}")
                        layer_of.setdefault(m, name)
                        exact_claim[m] = True
                    elif m not in exact_claim:
                        if m in layer_of and layer_of[m] != name:
                            problems.append(f"{m} is claimed by both {layer_of[m]} and {name}")
                        layer_of.setdefault(m, name)
    # The library root must not import a test module (they contain fixtures that depend on `sorryAx`).
    test_root = ROOT / (TEST_AGGREGATE + ".lean")
    if not test_root.exists():
        problems.append(f"{TEST_AGGREGATE}.lean is missing")
    else:
        tests = set(imports_of(test_root))
        for imp in imports_of(mods["SNFCert"]):
            if imp in tests:
                problems.append(f"SNFCert.lean imports the test module {imp} (it belongs in {TEST_AGGREGATE}.lean only)")
    unclaimed = [m for m in mods if m != "SNFCert" and m not in layer_of]
    for m in unclaimed:
        problems.append(f"{m} is not in any layer (add it to a [[lean_lib]] in lakefile.toml)")

    violations = []
    for m, p in mods.items():
        if m == "SNFCert":
            continue
        for imp in imports_of(p):
            if imp == AGGREGATE:
                violations.append((m, imp, layer_of.get(m, "?"), "aggregate"))
                continue
            lm, li = layer_of.get(m), layer_of.get(imp)
            if lm is None or li is None:
                continue
            ok = ALLOWED.get(lm)
            if ok is not None and li not in ok:
                violations.append((m, imp, lm, li))

    known_file = ROOT / "scripts" / "layers_known.txt"
    known = set()
    if known_file.exists():
        for line in known_file.read_text().splitlines():
            line = line.split("#")[0].strip()
            if line:
                known.add(tuple(s.strip() for s in line.split("->")))
    found = {(a, b) for a, b, _, _ in violations}
    new = sorted(found - known)
    stale = sorted(known - found)

    counts = {}
    for m, l in layer_of.items():
        counts[l] = counts.get(l, 0) + 1
    print("layers (modules per lib): " + ", ".join(f"{k}={v}" for k, v in sorted(counts.items())))
    if "--graph" in sys.argv:
        for m in sorted(layer_of):
            print(f"  {layer_of[m]:16s} {m}")
    print(f"import violations: {len(violations)} ({len(known & found)} known, {len(new)} new)")
    for a, b, la, lb in sorted(violations):
        tag = "known" if (a, b) in known else "NEW"
        print(f"  [{tag}] {a} ({la}) -> {b} ({lb})")
    for a, b in stale:
        problems.append(f"stale entry in layers_known.txt: {a} -> {b} (no longer a violation; remove it)")
    for p in problems:
        print("PROBLEM:", p)
    failed = bool(new or problems or (strict and violations))
    print("check_layers:", "FAIL" if failed else "OK")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
