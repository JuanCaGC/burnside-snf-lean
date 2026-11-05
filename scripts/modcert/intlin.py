"""Exact integer cokernel of a sparse relation matrix (own code, Python ints).  UNTRUSTED helper: used to compare
bn.py with the numbers recorded in the Julia REPORT.md.  Nothing in the certificates depends on it.

cokernel(rows, ncols) -> (free_rank, torsion)  where  Z^ncols / rowspan(rows) = Z^free_rank + sum Z/t for t in torsion.
Step 1: eliminate columns using entries +-1 (exact, keeps sparsity).  Step 2: dense Smith normal form of what is left.
"""
from math import gcd


def sparse_unit_elimination(rows, ncols):
    rows = [dict(r) for r in rows]
    alive = [True] * len(rows)
    col_rows = {}
    for i, r in enumerate(rows):
        for c in r:
            col_rows.setdefault(c, set()).add(i)
    eliminated = 0
    # process rows by increasing length (cheap pivots first)
    import heapq
    heap = [(len(r), i) for i, r in enumerate(rows)]
    heapq.heapify(heap)
    while heap:
        ln, i = heapq.heappop(heap)
        if not alive[i] or len(rows[i]) != ln:
            if alive[i] and rows[i]:
                heapq.heappush(heap, (len(rows[i]), i))
            continue
        r = rows[i]
        if not r:
            alive[i] = False
            continue
        # choose a +-1 entry whose column has the fewest other rows
        best = None
        for c, v in r.items():
            if v in (1, -1):
                w = len(col_rows[c])
                if best is None or w < best[0]:
                    best = (w, c, v)
        if best is None:
            continue  # no unit entry: leave for dense phase
        _, c, v = best
        alive[i] = False
        eliminated += 1
        for c2 in r:
            col_rows[c2].discard(i)
        for j in list(col_rows[c]):
            rj = rows[j]
            f = rj[c] * v  # v = +-1 so v^-1 = v
            for c2, x in r.items():
                y = rj.get(c2, 0) - f * x
                if y:
                    if c2 not in rj:
                        col_rows[c2].add(j)
                    rj[c2] = y
                else:
                    if c2 in rj:
                        del rj[c2]
                        col_rows[c2].discard(j)
            if rj:
                heapq.heappush(heap, (len(rj), j))
            else:
                alive[j] = False
        col_rows[c] = set()
    live = [rows[i] for i in range(len(rows)) if alive[i] and rows[i]]
    return live, eliminated


def smith_diagonal(M):
    """diagonal of the Smith normal form of a dense integer matrix (list of lists); nonzero entries only, >0."""
    M = [row[:] for row in M]
    m = len(M)
    n = len(M[0]) if m else 0
    diag = []
    t = 0
    while t < min(m, n):
        # find smallest nonzero abs entry in submatrix
        best = None
        for i in range(t, m):
            for j in range(t, n):
                x = M[i][j]
                if x and (best is None or abs(x) < best[0]):
                    best = (abs(x), i, j)
                    if best[0] == 1:
                        break
            if best and best[0] == 1:
                break
        if best is None:
            break
        _, i, j = best
        M[t], M[i] = M[i], M[t]
        for row in M:
            row[t], row[j] = row[j], row[t]
        while True:
            piv = M[t][t]
            changed = False
            for i in range(t + 1, m):
                if M[i][t]:
                    q = M[i][t] // piv
                    if q:
                        M[i] = [a - q * b for a, b in zip(M[i], M[t])]
                    if M[i][t]:
                        M[t], M[i] = M[i], M[t]
                        changed = True
                        break
            if changed:
                continue
            for j in range(t + 1, n):
                if M[t][j]:
                    q = M[t][j] // piv
                    if q:
                        for row in M:
                            row[j] -= q * row[t]
                    if M[t][j]:
                        for row in M:
                            row[t], row[j] = row[j], row[t]
                        changed = True
                        break
            if changed:
                continue
            # divisibility condition
            bad = None
            for i in range(t + 1, m):
                for j in range(t + 1, n):
                    if M[i][j] % piv:
                        bad = i
                        break
                if bad is not None:
                    break
            if bad is not None:
                M[t] = [a + b for a, b in zip(M[t], M[bad])]
                continue
            break
        diag.append(abs(M[t][t]))
        t += 1
    return diag


def cokernel(rows, ncols):
    live, eliminated = sparse_unit_elimination(rows, ncols)
    if not live:
        return ncols - eliminated, []
    cols = sorted({c for r in live for c in r})
    cidx = {c: i for i, c in enumerate(cols)}
    M = [[0] * len(cols) for _ in live]
    for i, r in enumerate(live):
        for c, v in r.items():
            M[i][cidx[c]] = v
    diag = smith_diagonal(M)
    rank = eliminated + len(diag)
    return ncols - rank, sorted(d for d in diag if d > 1)


def describe(free, tors):
    from collections import Counter
    parts = []
    for t, k in sorted(Counter(tors).items()):
        parts.append(f"(Z/{t})^{k}")
    if free:
        parts.append(f"Z^{free}")
    return " x ".join(parts) if parts else "0"
