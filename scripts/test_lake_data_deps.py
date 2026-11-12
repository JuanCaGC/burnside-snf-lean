#!/usr/bin/env python3
"""Behavioural test (task A3): Lake must treat the data files read by `#snf_cert` / `#bc_cert` / `#bc_auto` as inputs.

Per package, with probe modules M1, M2, … that each read some data files (probe = `SNFCert/Cert/TestDataDep.lean`,
`SNFCert/Lib/TestDataDep.lean`, `experiments/downstream/Downstream/{Snf,BC}.lean`), the script runs `lake build M1 M2 …` and

  * baseline, then build again with nothing changed        -> NO module is rebuilt   ("an unchanged file does not rebuild"),
  * for every data file F read by module M (one at a time):
      change ONE BYTE of F (remove the final newline; every format accepts that, cf. testdata/edge_nofinal_newline.txt)
                                                           -> M and the other modules of ITS library are rebuilt (modules of other libraries are not), build succeeds,
      restore F                                            -> the same modules are rebuilt again (the bytes differ from the last build).

The files are restored from an in-memory copy in a `finally`.  Main package: 3 files (`#snf_cert`; `#bc_cert` group file;
`#bc_cert` certificate file); external consumer `experiments/downstream` (own lakefile with its own `input_dir`s): 2 files.

usage: python3 scripts/test_lake_data_deps.py [--skip-downstream]        (~35 s warm)
Exit code 0 iff every check passes.  Needs the repo built (`lake build`); the downstream part also needs the downstream project
to have been built once (`bash experiments/downstream/run.sh`, as in the CI order; it is built here anyway if missing).
"""
import os
import re
import signal
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
os.environ["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + os.environ.get("PATH", "")

# (label, cwd, {module: [data files read by it, relative to cwd]}, {module: library it belongs to})
# Granularity: Lake mixes `needs` into EVERY module of the library, so a data file rebuilds all modules of the library that
# declares it, not only the module that reads it (this is why the main package has small separate test libraries).
PACKAGES = [
    ("main package", ".", {
        "SNFCert.Cert.TestDataDep": ["SNFCert/Cert/testdata/depcheck_snf.txt"],                       # #snf_cert, input_dir certTestdata
        "SNFCert.Lib.TestDataDep": ["tests/golden/depcheck.group", "tests/golden/depcheck.cert"],     # #bc_cert, input_dir goldenTests
    }, {"SNFCert.Cert.TestDataDep": "SNFCertCertTests", "SNFCert.Lib.TestDataDep": "SNFCertBCCmdTests"}),
    ("downstream consumer", "experiments/downstream", {
        "Downstream.Snf": ["Downstream/certs/mine.cert"],     # #snf_cert, input_dir downstreamCerts
        "Downstream.BC": ["Downstream/data/C3.group"],        # #bc_cert,  input_dir downstreamData
    }, {"Downstream.Snf": "Downstream", "Downstream.BC": "Downstream"}),   # one library: its two modules rebuild together
]

fails = []


def build(cwd, modules):
    """`lake build modules…`; returns (exit code, {module: 'Built'|'Replayed'|'none'}, output)."""
    r = subprocess.run(["lake", "build", *modules], cwd=ROOT / cwd, capture_output=True, text=True)
    out = r.stdout + r.stderr
    st = {}
    for m in modules:
        hit = re.search(r"^\S+ \[\d+/\d+\] (Built|Replayed|Building) " + re.escape(m) + r"\b", out, re.M)
        st[m] = hit.group(1) if hit else "none"
    return r.returncode, st, out


def check(label, step, rc, st, out, rebuilt):
    """`rebuilt`: the set of modules that must have been rebuilt in this step (all others must not)."""
    ok = rc == 0 and all((s == "Built") == (m in rebuilt) for m, s in st.items())
    shown = ", ".join(f"{m.split('.')[-2] + '.' + m.split('.')[-1] if m.startswith('SNFCert') else m}: "
                      f"{'REBUILT' if s == 'Built' else 'not rebuilt'}" for m, s in st.items())
    print(f"   {'ok  ' if ok else 'FAIL'} {step:<44} {shown}{'' if rc == 0 else f'  (exit {rc})'}")
    if not ok:
        fails.append(f"{label}: {step}: expected rebuilt = {sorted(rebuilt)}, got {st}, exit {rc}")
        if rc != 0:
            print("\n".join("      " + l[:200] for l in out.splitlines()[-12:]))


def package(label, cwd, mods, libs):
    print(f"== {label} ({cwd})")
    files = [(m, ROOT / cwd / f, f) for m, fs in mods.items() for f in fs]
    orig = {p: p.read_bytes() for _, p, _ in files}
    for _, p, f in files:
        if not orig[p].endswith(b"\n"):
            fails.append(f"{label}: {f} does not end with a newline; the probe edit would be a no-op")
            return
    names = list(mods)
    same_lib = lambda m: {x for x in names if libs[x] == libs[m]}
    try:
        rc, st, out = build(cwd, names)
        if rc != 0:
            fails.append(f"{label}: initial build failed")
            print(out[-800:])
            return
        rc, st, out = build(cwd, names)
        check(label, "nothing changed", rc, st, out, set())
        for m, p, f in files:
            p.write_bytes(orig[p][:-1])
            rc, st, out = build(cwd, names)
            check(label, f"1 byte removed from {Path(f).name}", rc, st, out, same_lib(m))
            p.write_bytes(orig[p])
            rc, st, out = build(cwd, names)
            check(label, f"{Path(f).name} restored", rc, st, out, same_lib(m))
        rc, st, out = build(cwd, names)
        check(label, "all restored, build again", rc, st, out, set())
    finally:
        for _, p, _ in files:
            p.write_bytes(orig[p])


def main():
    # SIGTERM/SIGHUP become SystemExit, so the `finally` in `package` restores the probed files (SIGKILL cannot be caught)
    for sig in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, lambda n, _f: sys.exit(128 + n))
    skip_dl = "--skip-downstream" in sys.argv
    t0 = time.time()
    for label, cwd, mods, libs in PACKAGES:
        if skip_dl and cwd != ".":
            continue
        package(label, cwd, mods, libs)
    print(f"test_lake_data_deps: {'FAIL' if fails else 'OK'} ({time.time() - t0:.0f} s)")
    for f in fails:
        print("  -", f)
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
