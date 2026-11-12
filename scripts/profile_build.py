#!/usr/bin/env python3
"""usage: profile_build.py OUT.tsv [--clean] [Module ...]
Build the project modules reachable from SNFCert.lean ONE AT A TIME in topological order with `lake build <Module>`
and record wall time and peak RSS (largest single process of the tree; RUSAGE_CHILDREN) per module.
Never runs two builds at once.  `--clean` first removes .lake/build (project only; Mathlib's cache is untouched)."""
import os, re, resource, shutil, subprocess, sys, time
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)
os.environ["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"]
args = sys.argv[1:]
out = args.pop(0)
clean = "--clean" in args
args = [a for a in args if a != "--clean"]

def path(m): return m.replace(".", "/") + ".lean"
def imports(m):
    return re.findall(r"^import\s+(\S+)", open(path(m)).read(), re.M)
order, seen = [], set()
def visit(m):
    if m in seen or not m.startswith("SNFCert"): return
    seen.add(m)
    for i in imports(m): visit(i)
    order.append(m)
visit("SNFCert")
if args: order = [m for m in order if m in args]
if clean:
    shutil.rmtree(".lake/build", ignore_errors=True)
rows = []
with open(out, "w") as f:
    f.write("module\twall_s\tpeak_rss_gb\trc\n")
    for m in order:
        # fresh process per module so ru_maxrss of children is per module
        code = ("import resource,subprocess,sys,time;t=time.time();"
                "r=subprocess.run(['lake','build',sys.argv[1]],stdout=subprocess.DEVNULL,stderr=open(sys.argv[2],'w'));"
                "print(r.returncode, round(time.time()-t,1), round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/(1073741824 if sys.platform=='darwin' else 1048576),2))")  # bytes on macOS, KiB on Linux
        os.makedirs("docs/reports/R1_data/logs", exist_ok=True)
        p = subprocess.run([sys.executable, "-c", code, m, f"docs/reports/R1_data/logs/{m}.log"], capture_output=True, text=True)
        rc, wall, rss = p.stdout.split()
        f.write(f"{m}\t{wall}\t{rss}\t{rc}\n"); f.flush()
        print(m, wall, rss, rc, flush=True)
