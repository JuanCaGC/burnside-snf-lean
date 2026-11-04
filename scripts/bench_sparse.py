#!/usr/bin/env python3
"""Task C1 benchmark: wall-clock and CPU time of `lake env lean` on one-certificate files.

usage: bench_sparse.py SCRATCH_DIR NAME [NAME ...]     (NAME in S3 S4 C2xS3 A5 D5 D7 S5 S6)

For each NAME it writes SCRATCH_DIR/Bench_<NAME>.lean (imports + the sparse certificate + the five
conjunct theorems + the assembled `check`, i.e. exactly the kernel work of `SparseInstances.lean` for
that certificate) and times it.  A baseline file with the same imports and no declarations measures the
import cost, so "net" = total - baseline.  Also times the OLD dense files, for comparison, if given as
`dense:<path>` arguments.
"""
import os, resource, subprocess, sys, time

SHAPE = {"S3": (10, 7), "S4": (54, 32), "C2xS3": (59, 42), "A5": (45, 26), "D5": (26, 16),
         "D7": (50, 29), "S5": (142, 68), "S6": (591, 259)}

def run(path):
    r0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    t = time.time()
    p = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True)
    wall = time.time() - t
    r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = (r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime)
    ok = p.returncode == 0
    errs = [l for l in (p.stdout + p.stderr).splitlines() if "error" in l]
    return ok, wall, cpu, errs

def bench_file(nm):
    m, n = SHAPE[nm]
    P = f"Data.Sparse.{nm}"
    return f"""import SNFCert.Sparse.Soundness
import SNFCert.Data.Sparse.{nm}
open SNFCert Sparse
def {nm}scert : SparseCertificate {m} {n} where
  A := {P}.A
  U := {P}.U
  V := {P}.V
  Uinv := {P}.Uinv
  Vinv := {P}.Vinv
  T := {P}.T
  d := {P}.d
theorem {nm}_shape : {nm}scert.checkShape = true := by decide +kernel
theorem {nm}_UA : {nm}scert.checkUA = true := by decide +kernel
theorem {nm}_TV : {nm}scert.checkTV = true := by decide +kernel
theorem {nm}_UUinv : {nm}scert.checkUUinv = true := by decide +kernel
theorem {nm}_VVinv : {nm}scert.checkVVinv = true := by decide +kernel
theorem {nm}_check : {nm}scert.check = true :=
  SparseCertificate.check_of_parts {nm}_shape {nm}_UA {nm}_TV {nm}_UUinv {nm}_VVinv
"""

def main(d, names):
    os.makedirs(d, exist_ok=True)
    print(f"{'file':34} {'ok':3} {'wall s':>8} {'cpu s':>8} {'net wall':>9}")
    for nm in names:
        if nm.startswith("dense:"):
            path = nm[6:]
            ok, w, c, e = run(path)
            print(f"{path:34} {'y' if ok else 'N':3} {w:8.1f} {c:8.1f}")
            continue
        base = os.path.join(d, f"Base_{nm}.lean")
        open(base, "w").write(f"import SNFCert.Sparse.Soundness\nimport SNFCert.Data.Sparse.{nm}\n")
        _, bw, bc, _ = run(base)
        path = os.path.join(d, f"Bench_{nm}.lean")
        open(path, "w").write(bench_file(nm))
        ok, w, c, e = run(path)
        print(f"{'sparse ' + nm:34} {'y' if ok else 'N':3} {w:8.1f} {c:8.1f} {w - bw:9.1f}   (baseline {bw:.1f})")
        for l in e[:3]:
            print("   ", l[:200])

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2:])
