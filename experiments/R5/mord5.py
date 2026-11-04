import sys
sys.argv_saved = sys.argv
sys.argv = ['x']
exec(open('mord.py').read().split("for p in [int(a)")[0])
def tor_order(t):
    o = 1
    for x in t: o *= x
    return o
def M_with(p, extra):
    pts = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0)]
    idx = {x: i for i, x in enumerate(pts)}
    rows = []
    for (a, b) in pts:
        r = {idx[(a, b)]: 1}
        for t in (((a - b) % p, b), (a, (b - a) % p)):
            r[idx[t]] = r.get(idx[t], 0) - 1
        rows.append({k: v for k, v in r.items() if v})
    for e in extra:
        rows.append({idx[k]: v for k, v in e.items()})
    return coker_invariants(len(pts), rows)
for p in [int(a) for a in sys.argv_saved[1:]]:
    base = M_with(p, [])
    c24 = (p * p - 1) // 24
    res = {}
    for name, el in [("(1,1)", {(1, 1): 1}), ("(0,1)", {(0, 1): 1}), ("(1,0)", {(1, 0): 1}), ("(1,1)-(2,2)", {(1, 1): 1, (2, 2): -1}),
                     ("(0,1)-(1,0)", {(0, 1): 1, (1, 0): -1}), ("(1,2)", {(1, 2): 1}), ("(1,2)-(2,1)", {(1, 2): 1, (2, 1): -1})]:
        q = M_with(p, [el])
        res[name] = (q[0] == base[0], tor_order(base[1]) // tor_order(q[1]) if q[0] == base[0] else None)
    print("p=%d (p^2-1)/24=%d  base=%s" % (p, c24, fmt(base)))
    for k, v in res.items(): print("    quotient by %-14s : rank unchanged (element torsion)=%s ; |<element>|=%s" % (k, v[0], v[1]))
