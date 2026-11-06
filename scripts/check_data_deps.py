#!/usr/bin/env python3
"""Static check (task A3): every data file named in a data-reading command is a declared build input of its library.

`#snf_cert "f"`, `#bc_cert group "g" n k cert "c"`, `#bc_auto group "g" n k` and `set_option snfCert.cacheDir "d"` read files at
ELABORATION time; Lake does not see that, so a file is only tracked if the `lean_lib` that contains the module lists an
`input_file` / `input_dir` covering it in `needs` (lakefile.toml, docs/reports/A3_lake_deps.md).  This script

  * scans `SNFCert/**/*.lean` (main package) and `experiments/downstream/Downstream/**/*.lean` (its own lakefile),
  * resolves every literal path like the commands do (relative to the package root, else to the directory of the Lean file),
  * finds the `lean_lib` that Lake resolves the module to (the LAST lib in the file that claims it: `Package.findModule?`,
    the aggregate `SNFCert` claims every `SNFCert.*` module) and checks that a `needs` entry covers the file or directory,
  * fails if a path is not covered, or if a lib with `needs` is declared before the aggregate (it would then lose the module).

Paths that do not exist (the negative tests deliberately name missing files) are reported as "absent", not as failures.
Dynamic path expressions (anything but a plain string literal) are listed as "not checked".  Exit code 0 iff no problem.
usage: python3 scripts/check_data_deps.py
"""
import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# command heads whose string literals are data files (group/cert/table inputs) or the cache directory option
CMD = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(#snf_cert|#bc_cert|#bc_auto)\b(.*)$')
OPT = re.compile(r'^\s*set_option\s+snfCert\.cacheDir\s+"([^"]+)"')
STR = re.compile(r'"([^"\\]*)"')
# literals that are not paths: block selectors (`block "S_3"`), `as` names are identifiers, `target` terms may hold strings
NOT_PATH = re.compile(r'\bblock\s+"[^"]*"')


def glob_matches(glob, mod):
    if glob.endswith(".+"):
        base = glob[:-2]
        return mod == base or mod.startswith(base + ".")
    return mod == glob


def code_lines(text):
    """(line number, text) of the lines outside block comments / docstrings (`/- ... -/`, nested) with `--` comments cut."""
    out, depth = [], 0
    for i, line in enumerate(text.splitlines(), 1):
        buf, k = [], 0
        while k < len(line):
            two = line[k:k + 2]
            if two == "/-":
                depth += 1
                k += 2
            elif two == "-/" and depth > 0:
                depth -= 1
                k += 2
            elif depth == 0 and two == "--":
                break
            else:
                if depth == 0:
                    buf.append(line[k])
                k += 1
        if buf:
            out.append((i, "".join(buf)))
    return out


def lib_claims(lib, mod):
    """Lake: globs match, or a root that is a prefix of `mod` and is itself matched by a glob (default glob = the roots)."""
    roots = lib.get("roots", [lib["name"]])
    globs = lib.get("globs", roots)
    if any(glob_matches(g, mod) for g in globs):
        return True
    return any((mod == r or mod.startswith(r + ".")) and any(glob_matches(g, r) for g in globs) for r in roots)


def load(pkg_dir):
    cfg = tomllib.loads((pkg_dir / "lakefile.toml").read_text())
    libs = cfg.get("lean_lib", [])
    inputs = {}
    for kind in ("input_file", "input_dir"):
        for t in cfg.get(kind, []):
            inputs[t["name"]] = (kind, (pkg_dir / t["path"]).resolve())
    return libs, inputs


def covered(path, needs, inputs):
    p = path.resolve()
    for n in needs:
        tgt = n.split("/", 1)[-1]  # "@/name" -> "name"; "name" -> "name"
        if tgt not in inputs:
            continue
        kind, q = inputs[tgt]
        if kind == "input_file" and p == q:
            return True
        if kind == "input_dir" and (p == q or q in p.parents):
            return True
    return False


def scan(pkg_dir, src_root, mod_of):
    libs, inputs = load(pkg_dir)
    problems, n_checked, absent, dynamic, generated = [], 0, [], [], []
    for f in sorted(src_root.rglob("*.lean")):
        mod = mod_of(f)
        if mod is None:
            continue
        owners = [l for l in libs if lib_claims(l, mod)]
        owner = owners[-1] if owners else None  # Package.findModule? = findSomeRev
        needs = owner.get("needs", []) if owner else []
        for i, line in code_lines(f.read_text()):
            m, o = CMD.match(line), OPT.match(line)
            if not (m or o):
                continue
            if o:
                lits = [o.group(1)]
            else:
                rest = NOT_PATH.sub("", m.group(2).split(" as ")[0].split(" target ")[0])
                lits = STR.findall(rest)
                if not lits:
                    dynamic.append(f"{f.relative_to(ROOT)}:{i}")
                    continue
            for lit in lits:
                if lit.startswith(".lake/"):  # written by the tests themselves (cache directories): outputs, not inputs
                    generated.append(f"{f.relative_to(ROOT)}:{i}: {lit}")
                    continue
                cands = [pkg_dir / lit, f.parent / lit]
                real = next((c for c in cands if c.exists()), None)
                if real is None:
                    absent.append(f"{f.relative_to(ROOT)}:{i}: {lit}")
                    continue
                n_checked += 1
                if owner is None:
                    problems.append(f"{f.relative_to(ROOT)}:{i}: module {mod} is claimed by no lean_lib")
                elif not covered(real, needs, inputs):
                    problems.append(f"{f.relative_to(ROOT)}:{i}: `{lit}` is read by {mod} (lib {owner['name']}) but no "
                                    f"input_file/input_dir in its `needs` {needs} covers it")
    return libs, problems, n_checked, absent, dynamic, generated


def order_problems(libs):
    """A lib with `needs` must come after every lib that also claims one of its modules (aggregate included)."""
    out = []
    names = [l["name"] for l in libs]
    for i, l in enumerate(libs):
        if not l.get("needs"):
            continue
        for j, k in enumerate(libs):
            if j > i and k["name"] == "SNFCert":
                out.append(f"lib {l['name']} has `needs` but is declared before the aggregate lib SNFCert: "
                           f"`Package.findModule?` picks the LAST claiming lib, so its modules would be built without `needs`")
        _ = names
    return out


def main():
    problems = []
    # main package
    def main_mod(f):
        rel = f.relative_to(ROOT).with_suffix("")
        return ".".join(rel.parts)
    libs, p1, n1, a1, d1, g1 = scan(ROOT, ROOT / "SNFCert", main_mod)
    problems += p1 + order_problems(libs)
    # downstream consumer (own lakefile; modules `Downstream.*`)
    dd = ROOT / "experiments" / "downstream"
    def dl_mod(f):
        return ".".join(f.relative_to(dd).with_suffix("").parts)
    libs2, p2, n2, a2, d2, g2 = scan(dd, dd / "Downstream", dl_mod)
    problems += p2 + order_problems(libs2)
    print(f"check_data_deps: {n1} data-file references in SNFCert/, {n2} in experiments/downstream "
          f"({len(a1) + len(a2)} absent files named on purpose, {len(g1) + len(g2)} under .lake/ = test outputs, "
          f"{len(d1) + len(d2)} not statically checkable)")
    for x in a1 + a2:
        print("  absent:", x)
    for x in g1 + g2:
        print("  generated (under .lake/, not an input):", x)
    for x in d1 + d2:
        print("  not checked (no string literal):", x)
    for p in problems:
        print("PROBLEM:", p)
    print("check_data_deps:", "FAIL" if problems else "OK")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
