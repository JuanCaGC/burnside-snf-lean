#!/usr/bin/env python3
"""Task R3, second pass: retry the (group, n) pairs that the first pass of bc_table.py could not reach
(status 'not_reached') with a larger budget / time limit, cheapest first, and merge the new rows into data/bc_table.csv.
usage: bc_pass2.py [--jobs 3] [--limit 900] [--budget 100000] [--mem 4.5] [--minutes 40] [--maxcost 400000]
A pair that is still not reached keeps status 'not_reached' (it is NOT a zero)."""
import argparse
import csv
import math
import multiprocessing as mp
import os
import sys
import time
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
csv.field_size_limit(10 ** 9)
import bc52  # noqa: E402
import bc_table  # noqa: E402
from bc_groups import make_group  # noqa: E402

ROOT = os.path.dirname(HERE)
CSV = os.path.join(ROOT, "data", "bc_table.csv")
INV = os.path.join(ROOT, "data", "group_invariants.csv")


def one(task):
    name, n, limit, budget = task
    t0 = time.time()
    try:
        G = make_group(name)
        B = bc52.BC52(G)
        try:
            r = B.bc(n, budget=budget, limit=limit)
        except MemoryError:
            r = None
    except MemoryError:
        r = None
    dt = time.time() - t0
    if r is None:
        return name, n, None, dt
    tot = r.total
    row = dict(group=name, order=G.n, n=n, free_rank=tot.free,
               torsion_invariants=bc_table.rle(tot.invariants()) if tot.prim else "",
               torsion_primary=" ".join(f"{q}^{m}" for q, m in sorted(tot.prim.items(), key=lambda t: (next(iter(bc52.factor(t[0]))), t[0]))),
               value=str(tot), n_classes=len(B.classes),
               n_classes_nonzero=sum(1 for c, g in r.per_class if not g.is_zero()), seconds=round(dt, 2), status="ok")
    return name, n, row, dt


def save(rows):
    tmp = CSV + ".tmp"
    with open(tmp, "w", newline="") as f:
        w = csv.DictWriter(f, bc_table.FIELDS)
        w.writeheader()
        for g in rows:
            for n in sorted(rows[g]):
                w.writerow(rows[g][n])
    os.replace(tmp, CSV)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--limit", type=int, default=900)
    ap.add_argument("--budget", type=int, default=100000)
    ap.add_argument("--mem", type=float, default=4.5)
    ap.add_argument("--minutes", type=float, default=40)
    ap.add_argument("--maxcost", type=int, default=400000)
    a = ap.parse_args()
    rows = defaultdict(dict)
    order = []
    for r in csv.DictReader(open(CSV)):
        if r["group"] not in rows:
            order.append(r["group"])
        rows[r["group"]][int(r["n"])] = r
    amax = {r["group"]: int(r["max_abelian_order"]) for r in csv.DictReader(open(INV))}
    tasks = []
    for g, d in rows.items():
        miss = [n for n, r in d.items() if r["status"] != "ok"]
        for n in miss:
            cost = math.comb(amax[g] + n - 1, n)
            if cost <= a.maxcost:
                tasks.append((cost, g, n))
    tasks.sort()
    print(f"{len(tasks)} pairs to retry (of {sum(1 for g in rows for r in rows[g].values() if r['status'] != 'ok')} missing)", flush=True)
    t0 = time.time()
    deadline = t0 + 60 * a.minutes
    done = ok = 0
    with mp.Pool(a.jobs, initializer=bc_table.init_worker, initargs=(a.mem,)) as pool:
        it = pool.imap_unordered(one, [(g, n, a.limit, a.budget) for _, g, n in tasks], chunksize=1)
        while True:
            try:
                name, n, row, dt = next(it)
            except StopIteration:
                break
            done += 1
            if row is not None:
                old = rows[name][n]
                row["family"] = old["family"]
                rows[name][n] = row
                ok += 1
                if done % 5 == 0 or True:
                    save(rows)
            print(f"[{done}/{len(tasks)}] {name} n={n}: {'ok ' + (row['value'][:60]) if row else 'still not reached'}  ({dt:.0f}s, elapsed {time.time() - t0:.0f}s)", flush=True)
            if time.time() > deadline:
                print("time cap reached; stopping (remaining pairs stay 'not_reached')", flush=True)
                pool.terminate()
                break
    save(rows)
    print(f"done: {ok} pairs newly computed, {done - ok} still not reached", flush=True)


if __name__ == "__main__":
    main()
