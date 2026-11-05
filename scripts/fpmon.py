#!/usr/bin/env python3
"""usage: fpmon.py FILE.lean  (macOS) run `lake env lean FILE` and poll `footprint -p PID` every second for the lean process:
prints the peak physical footprint (dirty + swapped private memory, i.e. NOT the memory-mapped Mathlib oleans) and the wall time."""
import re, subprocess, sys, time
f = sys.argv[1]
t = time.time()
p = subprocess.Popen(["lake", "env", "lean", f], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
peak = 0.0
def kids(pid):
    out = subprocess.run(["pgrep", "-P", str(pid)], capture_output=True, text=True).stdout.split()
    r = [pid]
    for k in out: r += kids(int(k))
    return r
while p.poll() is None:
    best = 0.0
    for pid in kids(p.pid):
        r = subprocess.run(["footprint", "-p", str(pid)], capture_output=True, text=True).stdout
        m = re.search(r"Footprint:\s+([\d.]+)\s*(KB|MB|GB)", r)
        if m:
            v = float(m.group(1)) * {"KB": 1/2**20, "MB": 1/1024, "GB": 1}[m.group(2)]
            best = max(best, v)
    peak = max(peak, best)
    time.sleep(1)
print(f"{f}\trc={p.returncode}\twall={time.time()-t:.1f}\tpeak_footprint={peak:.2f}GB")
