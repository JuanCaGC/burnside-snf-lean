#!/usr/bin/env bash
# Reproduces every file of this directory.  Run from the repository root:
#     bash docs/reports/repair_certificate_audit_data/reproduce.sh
# Needs only Python 3 (standard library).  Julia, OSCAR and Lean are NOT used.
# Optional: BASE=<commit> (default 3cc42b9) for the "before" runs; OTHER_ROOT=<another checkout> for an extra run on it.
set -u
D=docs/reports/repair_certificate_audit_data
BASE=${BASE:-3cc42b9}
mkdir -p "$D"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

# 1. BEFORE: the unchanged scripts of commit $BASE, run against the current data (the scripts locate the data from their own path)
mkdir -p "$TMP/scripts" && ln -s "$PWD/SNFCert" "$TMP/SNFCert"
git show "$BASE:scripts/audit_reparse.py"      > "$TMP/scripts/audit_reparse.py"
git show "$BASE:scripts/audit_reparse_ctor.py" > "$TMP/scripts/audit_reparse_ctor.py"
{ echo "# python $(python3 --version 2>&1); scripts from commit $BASE (sha256 below)";
  shasum -a 256 "$TMP/scripts/audit_reparse.py" "$TMP/scripts/audit_reparse_ctor.py" | sed "s#$TMP/##";
  echo; echo "## python3 -I scripts/audit_reparse.py   (the unchanged C5 script)";
  (cd "$TMP" && python3 -I scripts/audit_reparse.py > "$TMP/old.out" 2>&1; echo "exit status: $?" > "$TMP/old.rc"); tail -8 "$TMP/old.out"; cat "$TMP/old.rc";
  echo; echo "## python3 -I scripts/audit_reparse_ctor.py   (the C10 in-memory workaround: which files does it ever open?)";
  (cd "$TMP" && python3 -I scripts/audit_reparse_ctor.py 2>&1 | grep -E "namespace|ALL OK|PROBLEMS" | cut -c1-150);
  echo; echo "## files under SNFCert/ the unchanged script can reach (SNFCert/Data/*.lean, non-recursive):";
  ls SNFCert/Data/*.lean; echo "## data modules it never reads:"; ls SNFCert/Data/Sparse/*.lean SNFCert/Lib/Data/*.lean; } > "$D/before_unchanged_scripts.txt" 2>&1

# 2. unit tests of the repaired auditor
python3 -I scripts/test_audit_reparse.py -v > "$D/unit_tests.txt" 2>&1; echo "unit tests: exit $?"

# 3. the audit itself: discovery, all production certificates, single-entry mutations, fixtures survey
python3 -I scripts/audit_reparse.py --mutate --fixtures --json "$D/audit_full.json" > "$D/audit_full.txt" 2>&1; echo "audit: exit $?"

# 4. the old command line (legacy comparison of a Lean namespace with a text certificate)
python3 -I scripts/audit_reparse_ctor.py S3=certs/snf_certificates.txt S4=certs/snf_certificates.txt C2xS3=certs/c2s3_certificate.txt \
    > "$D/legacy_ctor_wrapper.txt" 2>&1; echo "legacy wrapper: exit $?"

# 5. an optional second checkout
if [ -n "${OTHER_ROOT:-}" ]; then
  python3 -I scripts/audit_reparse.py --root "$OTHER_ROOT" --mutate > "$D/audit_other_root.txt" 2>&1; echo "other root: exit $?"
fi

# 7. do the tests have teeth?  Run the unit tests against four deliberately broken COPIES of the auditor (the real file is not touched)
python3 - "$PWD" > "$D/auditor_mutants.txt" 2>&1 <<'PY'
import os, shutil, subprocess, sys, tempfile
root = sys.argv[1]
MUTANTS = {
 "M1 Int.negSucc n read as -n (the original bug, off by one)": ('return n if s == "Int.ofNat" else -(n + 1)', 'return n if s == "Int.ofNat" else -n'),
 "M2 repeated columns overwrite instead of adding (breaks the Lean meaning of sparse rows)": ("acc[j] = acc.get(j, 0) + v\n            out.append", "acc[j] = v\n            out.append"),
 "M3 the check T*V = diag(d) is skipped": ('add("T*V = diag(d)", c.T.mul(c.V).same(Dm), c.T.mul(c.V).first_diff(Dm))', "pass"),
 "M4 the left-inverse checks Uinv*U = I, Vinv*V = I are skipped (mathematically redundant for square integer matrices)": ('        add(f"{k}inv*{k} = I", Xinv.mul(X).same(I), Xinv.mul(X).first_diff(I) if not Xinv.mul(X).same(I) else "")\n', ""),
}
src = open(os.path.join(root, "scripts/audit_reparse.py")).read()
for name, (a, b) in MUTANTS.items():
    assert a in src, name
    d = tempfile.mkdtemp()
    os.makedirs(d + "/scripts")
    for fn in ("test_audit_reparse.py",):
        shutil.copy(os.path.join(root, "scripts", fn), d + "/scripts/" + fn)
    open(d + "/scripts/audit_reparse.py", "w").write(src.replace(a, b, 1))
    for link in ("certs", "SNFCert"):
        os.symlink(os.path.join(root, link), d + "/" + link)
    out = subprocess.run([sys.executable, "scripts/test_audit_reparse.py"], cwd=d, capture_output=True, text=True).stderr.strip().splitlines()
    print(f"{name}\n    -> {out[-1]}   ({out[-3] if len(out) > 2 else ''})")
    shutil.rmtree(d)
PY
echo "auditor mutants: done"

# 6. environment and inputs
{ echo "date_utc: $(date -u +%Y-%m-%dT%H:%M:%SZ)"; echo "python: $(python3 --version 2>&1)"; echo "platform: $(uname -a)";
  echo "git HEAD: $(git rev-parse HEAD)  branch: $(git rev-parse --abbrev-ref HEAD)"; echo "--- git status --short"; git status --short;
  echo "--- sha256 of the audit scripts"; shasum -a 256 scripts/audit_reparse.py scripts/audit_reparse_ctor.py scripts/test_audit_reparse.py; } > "$D/environment.txt"
python3 - <<'PY' > "$D/inputs.sha256"
import hashlib, json
rep = json.load(open("docs/reports/repair_certificate_audit_data/audit_full.json"))
d = rep["discovery"]
files = sorted({x[0] for k in ("lean_production", "text_production", "text_fixture") for x in d[k]})
for f in files:
    print(hashlib.sha256(open(f, "rb").read()).hexdigest(), f)
PY
echo "done: $(wc -l < "$D/inputs.sha256") input files hashed"
