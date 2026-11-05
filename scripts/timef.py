#!/usr/bin/env python3
"""usage: timef.py FILE.lean ...   (macOS) run `lake env lean FILE` under /usr/bin/time -l and print one TSV line per file:
file, wall s, user s, sys s, max RSS GB (includes the memory-mapped Mathlib oleans), peak memory footprint GB (private working set).
/proc does not exist on macOS, so scripts/memprof.py does not work there; this is its replacement for single files."""
import re, subprocess, sys, time
for f in sys.argv[1:]:
    t = time.time()
    r = subprocess.run(["/usr/bin/time", "-l", "lake", "env", "lean", f], capture_output=True, text=True)
    wall = time.time() - t
    err = r.stderr
    def g(pat):
        m = re.search(pat, err)
        return float(m.group(1)) if m else float("nan")
    real = g(r"([\d.]+)\s+real"); user = g(r"([\d.]+)\s+user"); sysc = g(r"([\d.]+)\s+sys")
    rss = g(r"(\d+)\s+maximum resident set size") / 2**30
    fp = g(r"(\d+)\s+peak memory footprint") / 2**30
    errs = [l for l in (r.stdout + err).splitlines() if "error" in l]
    print(f"{f}\trc={r.returncode}\twall={wall:.1f}\tuser={user:.1f}\tsys={sysc:.1f}\trss={rss:.2f}GB\tfootprint={fp:.2f}GB", flush=True)
    for l in errs[:5]: print("   ", l[:200])
