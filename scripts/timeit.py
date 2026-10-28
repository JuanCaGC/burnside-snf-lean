#!/usr/bin/env python3
"""usage: timeit.py SECONDS file.lean ... -- time `lake env lean` per file, with a timeout."""
import subprocess, sys, time
limit = int(sys.argv[1])
for f in sys.argv[2:]:
    t = time.time()
    try:
        r = subprocess.run(["lake", "env", "lean", f], capture_output=True, text=True, timeout=limit)
        out = (r.stdout + r.stderr).strip().splitlines()
        status = "ok" if r.returncode == 0 else f"exit {r.returncode}"
    except subprocess.TimeoutExpired:
        out, status = [], f"TIMEOUT>{limit}s"
    print(f"=== {f}: {status} in {time.time()-t:.1f}s")
    for l in out[:8]:
        print("   ", l[:200])
