#!/usr/bin/env python3
"""usage: memtime.py SECONDS cmd args...  -- run a command with a timeout; print wall time and peak RSS of the
process tree (this machine has no /usr/bin/time).  Exit code is the command's."""
import resource, subprocess, sys, time
limit = int(sys.argv[1])
t = time.time()
p = subprocess.Popen(sys.argv[2:])
try:
    rc = p.wait(timeout=limit)
except subprocess.TimeoutExpired:
    p.kill(); p.wait(); rc = "TIMEOUT"
# ru_maxrss is in bytes on macOS and in KiB on Linux
peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / (1024 ** 3 if sys.platform == "darwin" else 1024 ** 2)
print(f"[memtime] rc={rc} wall={time.time()-t:.1f}s peakRSS={peak:.2f} GB", file=sys.stderr)
sys.exit(rc if isinstance(rc, int) else 124)
