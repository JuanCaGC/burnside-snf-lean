#!/usr/bin/env python3
"""Task R3: compute BC_n(G) for many groups with bc52.py and write data/bc_table.csv + data/group_invariants.csv.

usage:  bc_table.py [--jobs 4] [--only NAME[,NAME..]] [--family FAM] [--limit SECONDS] [--out data/bc_table.csv]
Every row is COMPUTED by bc52.py (Theorem 5.2).  A row with status != ok means "not reached" (budget / time / memory),
NOT "zero".
"""
import argparse
import csv
import itertools
import math
import multiprocessing as mp
import os
import resource
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bc52  # noqa: E402
from bc_groups import make_group  # noqa: E402

ROOT = os.path.dirname(HERE)
NMAX = 12


# ------------------------------------------------------------------------------------------ the group list
def partitions(n, maxpart=None):
    maxpart = maxpart or n
    if n == 0:
        yield []
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield [k] + rest


def abelian_types(N):
    """all abelian groups of order N, as lists of invariant factors d_1 | d_2 | ... | d_k (ascending)"""
    fac = bc52.factor(N)
    per_prime = []
    for p, e in sorted(fac.items()):
        per_prime.append([(p, part) for part in partitions(e)])
    out = []
    for combo in itertools.product(*per_prime):
        k = max(len(part) for _, part in combo)
        d = [1] * k
        for p, part in combo:
            for i, e in enumerate(part):  # largest exponent -> last (largest) invariant factor
                d[k - 1 - i] *= p ** e
        out.append(sorted(d))
    return out


def group_list():
    L = []  # (family, name)
    for N in range(2, 65):
        for d in abelian_types(N):
            nm = "x".join(f"C{x}" for x in d)
            L.append(("cyclic" if len(d) == 1 else "abelian", nm))
    for n in range(3, 51):
        L.append(("dihedral", f"D{n}"))
    for n in range(2, 26):
        L.append(("dicyclic", f"Dic{n}"))
    for nm in ["S3", "S4", "S5", "S6"]:
        L.append(("symmetric", nm))
    for nm in ["A4", "A5", "A6"]:
        L.append(("alternating", nm))
    for p in (5, 7, 11, 13):
        L.append(("AGL1", f"AGL1_{p}"))
    for p, k in [(7, 3), (11, 5), (13, 3), (13, 4), (13, 6), (17, 4), (19, 3), (31, 3), (31, 5), (37, 3), (43, 3)]:
        L.append(("frobenius", f"F{p}_{k}"))
    for nm in ["SL23", "ASL23", "PSL27", "PSL28", "SD16", "M16", "C4:C4", "C2^2:C4", "C3^2:C4", "C3^2:C2"]:
        L.append(("other", nm))
    for nm in ["ES27p", "ES27m", "ES32p", "ES32m", "He5", "He7"]:
        L.append(("extraspecial", nm))
    for nm in ["S3xC2", "S3xC3", "S3xC4", "S3xC5", "S3xS3", "S3xC2xC2", "S4xC2", "A4xC2", "A4xC3", "D4xC2", "D4xC3", "D4xC5",
               "Q8xC2", "Q8xC3", "D5xC2", "D5xC3", "D5xD5", "D7xC2", "D7xC3", "A5xC2", "Dic3xC2", "Dic3xC3", "D4xS3",
               "Q8xS3", "A4xS3", "S4xC3", "D4xD4", "Q8xQ8", "D4xQ8", "C3^2:C4xC2"]:
        L.append(("product", nm))
    return L


def rle(inv):
    """invariant factors d_1 | d_2 | ... in run-length form: [2,2,2,4] -> '2*3 4'"""
    out, i = [], 0
    while i < len(inv):
        j = i
        while j < len(inv) and inv[j] == inv[i]:
            j += 1
        out.append(str(inv[i]) if j - i == 1 else f"{inv[i]}*{j - i}")
        i = j
    return " ".join(out)


# ------------------------------------------------------------------------------------------ worker
def init_worker(mem_gb):
    lim = int(mem_gb * 2 ** 30)
    resource.setrlimit(resource.RLIMIT_AS, (lim, lim))


def run_group(args):
    fam, name, limit, budget = args
    t0 = time.time()
    rows = []
    try:
        G = make_group(name)
        B = bc52.BC52(G)
    except (MemoryError, Exception) as e:  # noqa: BLE001
        return fam, name, [], None, f"setup failed: {type(e).__name__}: {e}"
    l, a, maxl = B.invariants() if not G.is_abelian() else (G.exponent(), G.n, [G.n])
    lmax = max(G.orders())
    inv = dict(group=name, family=fam, order=G.n, abelian=int(G.is_abelian()), exponent=l, max_element_order=lmax,
               max_abelian_order=a, maximal_abelian_orders=" ".join(map(str, maxl)), vanishing_bound=lmax + a - 1,
               n_classes=len(B.classes), class_seconds=round(B.t_classes, 2))
    zeros = 0
    for n in range(1, NMAX + 1):
        t1 = time.time()
        try:
            r = B.bc(n, budget=budget, limit=limit)
        except MemoryError:
            r = None
        dt = time.time() - t1
        if r is None:
            rows.append(dict(group=name, family=fam, order=G.n, n=n, free_rank="", torsion_invariants="", torsion_primary="",
                             value="", n_classes=len(B.classes), n_classes_nonzero="", seconds=round(dt, 2),
                             status="not_reached"))
            break
        tot = r.total
        rows.append(dict(group=name, family=fam, order=G.n, n=n, free_rank=tot.free,
                         torsion_invariants=rle(tot.invariants()) if tot.prim else "",
                         torsion_primary=" ".join(f"{q}^{m}" for q, m in sorted(tot.prim.items(), key=lambda t: (next(iter(bc52.factor(t[0]))), t[0]))),
                         value=str(tot), n_classes=len(B.classes),
                         n_classes_nonzero=sum(1 for c, g in r.per_class if not g.is_zero()), seconds=round(dt, 2), status="ok"))
        zeros = zeros + 1 if tot.is_zero() else 0
        if n >= 4 and zeros >= 2:
            break
    inv["total_seconds"] = round(time.time() - t0, 2)
    return fam, name, rows, inv, "ok"


FIELDS = ["group", "family", "order", "n", "free_rank", "torsion_invariants", "torsion_primary", "value", "n_classes",
          "n_classes_nonzero", "seconds", "status"]
INV_FIELDS = ["group", "family", "order", "abelian", "exponent", "max_element_order", "max_abelian_order",
              "maximal_abelian_orders", "vanishing_bound", "n_classes", "class_seconds", "total_seconds"]


def inv_only(args):
    fam, name, ncl = args
    G = make_group(name)
    if G.is_abelian():  # no need to enumerate the classes: the only maximal abelian subgroup is G
        l, a, maxl, nclasses, tcl = G.exponent(), G.n, [G.n], ncl, ""
    else:
        B = bc52.BC52(G)
        l, a, maxl = B.invariants()
        nclasses, tcl = len(B.classes), round(B.t_classes, 2)
    lmax = max(G.orders())
    return dict(group=name, family=fam, order=G.n, abelian=int(G.is_abelian()), exponent=l, max_element_order=lmax,
                max_abelian_order=a, maximal_abelian_orders=" ".join(map(str, maxl)), vanishing_bound=lmax + a - 1,
                n_classes=nclasses, class_seconds=tcl, total_seconds="")


def refresh_invariants(path, jobs, mem):
    """recompute group_invariants.csv (no BC_n computation) for every group that occurs in bc_table.csv"""
    seen = {}
    with open(os.path.join(ROOT, "data", "bc_table.csv")) as f:
        for r in csv.DictReader(f):
            seen[r["group"]] = (r["family"], r["n_classes"])
    tasks = [(fam, g, ncl) for g, (fam, ncl) in sorted(seen.items(), key=lambda t: int(t[1][1]))]
    tasks.reverse()
    with mp.Pool(jobs, initializer=init_worker, initargs=(mem,)) as pool, open(path, "w", newline="") as f:
        w = csv.DictWriter(f, INV_FIELDS)
        w.writeheader()
        for row in pool.imap_unordered(inv_only, tasks):
            w.writerow(row)
            f.flush()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--refresh-invariants", action="store_true", help="only recompute data/group_invariants.csv")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--only", default="")
    ap.add_argument("--family", default="")
    ap.add_argument("--limit", type=int, default=100, help="seconds per B_n(H) computation")
    ap.add_argument("--budget", type=int, default=30000, help="max generating multisets per B_n(H)")
    ap.add_argument("--mem", type=float, default=3.5, help="GB address space per worker")
    ap.add_argument("--out", default=os.path.join(ROOT, "data", "bc_table.csv"))
    ap.add_argument("--inv", default=os.path.join(ROOT, "data", "group_invariants.csv"))
    ap.add_argument("--append", action="store_true")
    a = ap.parse_args()
    if a.refresh_invariants:
        refresh_invariants(a.inv, a.jobs, a.mem)
        return
    L = group_list()
    if a.only:
        want = set(a.only.split(","))
        L = [x for x in L if x[1] in want]
        extra = want - {x[1] for x in L}
        L += [("custom", nm) for nm in sorted(extra)]
    if a.family:
        L = [x for x in L if x[0] == a.family]
    os.makedirs(os.path.dirname(a.out), exist_ok=True)

    def cost(x):  # crude: biggest groups first for load balancing
        try:
            N = int(__import__("re").search(r"\d+", x[1]).group())
        except Exception:  # noqa: BLE001
            N = 50
        return -N
    L.sort(key=cost)
    tasks = [(f, nm, a.limit, a.budget) for f, nm in L]
    mode = "a" if a.append else "w"
    done = 0
    t0 = time.time()
    with open(a.out, mode, newline="") as f1, open(a.inv, mode, newline="") as f2:
        w1 = csv.DictWriter(f1, FIELDS)
        w2 = csv.DictWriter(f2, INV_FIELDS)
        if not a.append:
            w1.writeheader()
            w2.writeheader()
        with mp.Pool(a.jobs, initializer=init_worker, initargs=(a.mem,)) as pool:
            for fam, name, rows, inv, st in pool.imap_unordered(run_group, tasks):
                done += 1
                if st != "ok":
                    print(f"[{done}/{len(tasks)}] {name}: {st}", flush=True)
                    continue
                w1.writerows(rows)
                f1.flush()
                w2.writerow({k: inv.get(k, "") for k in INV_FIELDS})
                f2.flush()
                last = rows[-1]
                print(f"[{done}/{len(tasks)}] {name} |G|={inv['order']} n<={max(r['n'] for r in rows)} "
                      f"BC_2={next((r['value'] for r in rows if r['n'] == 2), '?')[:60]}  {inv['total_seconds']}s "
                      f"(elapsed {time.time() - t0:.0f}s){' [' + last['status'] + ' at n=' + str(last['n']) + ']' if last['status'] != 'ok' else ''}",
                      flush=True)


if __name__ == "__main__":
    main()
