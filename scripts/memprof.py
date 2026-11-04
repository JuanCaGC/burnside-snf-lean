#!/usr/bin/env python3
"""usage: memprof.py SECONDS cmd args...
Run a command (timeout SECONDS) and sample /proc every 0.2 s for the whole process tree.  Reports wall time and
the peaks of: total VmRSS, RssAnon (private heap/stack: the memory that can really OOM the box),
RssFile (file-backed, e.g. the memory-mapped Mathlib .olean files: reclaimable page cache), and the VmHWM of the biggest
single process.  Writes one summary line to stderr:
  [memprof] rc=.. wall=..s peakRSS=..GB peakAnon=..GB peakFile=..GB maxHWM=..GB
Peaks of the sums are taken at the same instant for RSS, and independently for Anon / File."""
import os, subprocess, sys, time

def children_map():
    m = {}
    for pid in os.listdir("/proc"):
        if not pid.isdigit(): continue
        try:
            with open(f"/proc/{pid}/stat") as f:
                s = f.read()
            ppid = int(s[s.rindex(")") + 2:].split()[1])
            m.setdefault(ppid, []).append(int(pid))
        except Exception:
            pass
    return m

def tree(root, m):
    out, st = [], [root]
    while st:
        p = st.pop(); out.append(p); st.extend(m.get(p, []))
    return out

def status(pid):
    d = {}
    try:
        with open(f"/proc/{pid}/status") as f:
            for line in f:
                k, _, v = line.partition(":")
                if k in ("VmRSS", "RssAnon", "RssFile", "VmHWM"):
                    d[k] = int(v.split()[0])
    except Exception:
        pass
    return d

limit = int(sys.argv[1])
t0 = time.time()
p = subprocess.Popen(sys.argv[2:])
pk = {"rss": 0, "anon": 0, "file": 0, "hwm": 0}
rc = None
while True:
    rc = p.poll()
    if rc is not None: break
    if time.time() - t0 > limit:
        p.kill(); p.wait(); rc = "TIMEOUT"; break
    ps = tree(p.pid, children_map())
    sts = [status(x) for x in ps]
    pk["rss"] = max(pk["rss"], sum(s.get("VmRSS", 0) for s in sts))
    pk["anon"] = max(pk["anon"], sum(s.get("RssAnon", 0) for s in sts))
    pk["file"] = max(pk["file"], sum(s.get("RssFile", 0) for s in sts))
    pk["hwm"] = max([pk["hwm"]] + [s.get("VmHWM", 0) for s in sts])
    time.sleep(0.2)
g = lambda k: pk[k] / 1048576
import resource as _r
_u = _r.getrusage(_r.RUSAGE_CHILDREN)
print(f"[memprof] rc={rc} wall={time.time()-t0:.1f}s cpu={_u.ru_utime+_u.ru_stime:.0f}s peakRSS={g('rss'):.2f}GB peakAnon={g('anon'):.2f}GB "
      f"peakFile={g('file'):.2f}GB maxHWM={g('hwm'):.2f}GB", file=sys.stderr)
sys.exit(rc if isinstance(rc, int) else 124)
