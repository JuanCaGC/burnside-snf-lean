#!/usr/bin/env python3
"""usage: stage_times.py DIR [--only REGEX]   (task R9, macOS-friendly)
Build the modules of a staged directory (e.g. SNFCert/BC/StageF/A5) one at a time in dependency order with `lake build MODULE`
and print, per module, wall time and CPU time (user+sys of lake and all its children, from getrusage), plus the max RSS of the
biggest process (includes the memory-mapped Mathlib oleans).  Output: TSV on stdout."""
import os, re, resource, subprocess, sys, time
d = sys.argv[1].rstrip("/")
only = sys.argv[sys.argv.index("--only") + 1] if "--only" in sys.argv else None
mods = {}
for f in sorted(os.listdir(d)):
    if f.endswith(".lean"):
        name = d.replace("/", ".") + "." + f[:-5]
        imps = re.findall(r"^import (\S+)", open(os.path.join(d, f)).read(), re.M)
        mods[name] = imps
order, seen = [], set()
def visit(m):
    if m in seen or m not in mods: return
    seen.add(m)
    for i in mods[m]: visit(i)
    order.append(m)
for m in mods: visit(m)
tot_cpu = tot_wall = 0.0
print("module\twall_s\tcpu_s\tmaxrss_GB\trc")
for m in order:
    if only and not re.search(only, m): continue
    r0 = resource.getrusage(resource.RUSAGE_CHILDREN); t = time.time()
    p = subprocess.run(["lake", "build", m], capture_output=True, text=True)
    r1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    wall = time.time() - t
    cpu = (r1.ru_utime - r0.ru_utime) + (r1.ru_stime - r0.ru_stime)
    tot_cpu += cpu; tot_wall += wall
    print(f"{m}\t{wall:.1f}\t{cpu:.1f}\t{r1.ru_maxrss/2**30:.2f}\t{p.returncode}", flush=True)
    if p.returncode:
        print("\n".join(l for l in (p.stdout + p.stderr).splitlines() if "error" in l)[:2000]); break
print(f"TOTAL\t{tot_wall:.1f}\t{tot_cpu:.1f}")
