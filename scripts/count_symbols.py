#!/usr/bin/env python3
"""usage: count_symbols.py GROUP N      GROUP in S4 S5 A5 C2xS3 S3 C3 ...
Counts, from the DIRECT definition (the same recipe as SNFCert/BC/Model.lean, re-implemented in Python, UNTRUSTED), the
quantities that decide the cost of the staged kernel proof: |G|, #subgroups, #abelian H != 1, #symbols, the number of raw
(C) rows (symbols x |G|), the number of non-trivial distinct (C) rows (= sum over conjugation orbits of o(o-1)), and
#(V),(B2) rows.  Validation: S4 n=2 -> 107 symbols (certs/oracle/direct_symbols_S4_n2.txt), 542 rows after dropTrivialRows."""
import itertools, math, sys
from functools import reduce

def compose(p, q):            # (p*q)(x) = p(q(x))
    return tuple(p[i] for i in q)
def inverse(p):
    r = [0] * len(p)
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
def gen_group(gens, deg):
    e = tuple(range(deg)); G = {e}; fr = [e]
    while fr:
        nf = []
        for x in fr:
            for g in gens:
                y = compose(x, g)
                if y not in G: G.add(y); nf.append(y)
        fr = nf
    return sorted(G)
def group(name):
    if name == "S3": return gen_group([(1,0,2),(1,2,0)], 3)
    if name == "S4": return gen_group([(1,0,2,3),(1,2,3,0)], 4)
    if name == "S5": return gen_group([(1,0,2,3,4),(1,2,3,4,0)], 5)
    if name == "A5": return gen_group([(1,2,0,3,4),(1,2,3,4,0)], 5)
    if name == "C3": return gen_group([(1,2,0)], 3)
    if name == "C2xS3": return gen_group([(1,0,2,3,4),(0,2,1,3,4),(0,1,2,4,3)], 5)  # S3 x C2 acting on 3+2 points
    raise SystemExit("unknown group")

def main(name, n):
    G = group(name); N = len(G); idx = {g: i for i, g in enumerate(G)}
    mul = [[idx[compose(a, b)] for b in G] for a in G]
    e = idx[tuple(range(len(G[0])))]
    inv = [idx[inverse(g)] for g in G]
    def closure(gens):
        S = {e}; fr = [e]
        while fr:
            nf = []
            for x in fr:
                for g in gens:
                    y = mul[x][g]
                    if y not in S: S.add(y); nf.append(y)
            fr = nf
        return frozenset(S)
    cyc = {closure([g]) for g in range(N)}
    subs = {frozenset([e])} | cyc
    # replica of GTab.subgroups / joinStep: reps = one generator per cyclic subgroup; every known subgroup is joined with every
    # rep not in it; the number of `closure` calls per round is what the kernel pays for (the `nw` theorems of the stage files)
    rep_gens = []; seen_c = set()
    for g in range(N):
        c = closure([g])
        if c not in seen_c: seen_c.add(c); rep_gens.append(g)
    known = {frozenset([e]): [()]}          # subgroup -> generating tuple (first found)
    rounds = []; known_sets = {frozenset([e])}
    while True:
        calls = 0; new = set()
        for A in list(known_sets):
            for g in rep_gens:
                if g not in A:
                    calls += 1; new.add(closure(list(A) + [g]))
        before = len(known_sets); known_sets |= new
        rounds.append((before, calls))
        if len(known_sets) == before: break
    subs = known_sets
    def order(x):
        k, c = 1, x
        while c != e: c = mul[c][x]; k += 1
        return k
    D = reduce(math.lcm, (order(x) for x in range(N)), 1)
    def cent(H): return [g for g in range(N) if all(mul[g][h] == mul[h][g] for h in H)]
    abel = [H for H in subs if len(H) > 1 and all(mul[a][b] == mul[b][a] for a in H for b in H)]
    def chars(H):
        Hs = sorted(H); pos = {h: i for i, h in enumerate(Hs)}
        gens = []; cur = frozenset([e])
        for h in Hs:
            if h not in cur: gens.append(h); cur = closure(gens)
        res = set()
        for vs in itertools.product(*[[v for v in range(D) if (order(g) * v) % D == 0] for g in gens]):
            asg = {e: 0}; fr = [e]; ok = True
            while fr and ok:
                nf = []
                for x in fr:
                    for g, v in zip(gens, vs):
                        y = mul[x][g]; val = (asg[x] + v) % D
                        if y not in asg: asg[y] = val; nf.append(y)
                        elif asg[y] != val: ok = False
                fr = nf
            if ok and all(h in asg for h in Hs):
                chi = tuple(asg[h] for h in Hs)
                if all(chi[pos[mul[a][b]]] == (chi[pos[a]] + chi[pos[b]]) % D for a in Hs for b in Hs): res.add(chi)
        return Hs, sorted(res)
    def span(D, zero, gs):
        S = {zero}; fr = [zero]
        while fr:
            nf = []
            for s in fr:
                for g in gs:
                    t = tuple((a + b) % D for a, b in zip(s, g))
                    if t not in S: S.add(t); nf.append(t)
            fr = nf
        return S
    symbols = []     # (H, Y, beta) with H,Y sorted tuples, beta sorted tuple of chars
    for H in sorted(abel, key=lambda h: sorted(h)):
        Hs, allc = chars(H)
        assert len(allc) == len(Hs), "|H^| != |H|"
        zero = tuple(0 for _ in Hs); nz = [c for c in allc if c != zero]
        Z = set(cent(H))
        ys = [Y for Y in subs if H <= Y and Y <= Z]
        for r in range(1, n + 1):
            for beta in itertools.combinations_with_replacement(nz, r):
                if len(span(D, zero, beta)) == len(allc):
                    for Y in ys: symbols.append((tuple(Hs), tuple(sorted(Y)), beta))
    # conjugation action
    def act(g, s):
        Hs, Ys, beta = s
        gi = inv[g]
        H2 = tuple(sorted(mul[mul[g][h]][gi] for h in Hs))
        Y2 = tuple(sorted(mul[mul[g][y]][gi] for y in Ys))
        pos = {h: i for i, h in enumerate(Hs)}
        def conjchr(b):   # b^g(h') = b(g^-1 h' g)
            return tuple(b[pos[mul[mul[gi][h2]][g]]] for h2 in H2)
        return (H2, Y2, tuple(sorted(conjchr(b) for b in beta)))
    sset = {s: i for i, s in enumerate(symbols)}
    seen = set(); crow = 0
    for s in symbols:
        for g in range(N):
            t = act(g, s)
            assert t in sset
            if t != s: seen.add((sset[s], sset[t]))
    crow = len(seen)
    # dedup cost model: simulate `acc.contains r` over the (C) rows in the order of the symbols list (UNTRUSTED estimate:
    # symbol order differs from Lean's, V/B2 rows ignored); compares = list positions scanned
    acc = {}; compares = 0; nraw = 0
    for s_ in symbols:
        for g in range(N):
            t = act(g, s_)
            if t == s_: continue
            nraw += 1
            key = (sset[s_], sset[t])
            if key in acc: compares += acc[key] + 1
            else: compares += len(acc); acc[key] = len(acc)
    # (V): a row when b_i + b_j = 0 for some i<j ; (B2): one row per pair i<j (b_i==b_j: 1 row; else 1 row)
    v = b2 = 0
    for (Hs, Ys, beta) in symbols:
        r = len(beta)
        pairs = [(i, j) for i in range(r) for j in range(i + 1, r)]
        b2 += len(pairs)
        if any(all((x + y) % D == 0 for x, y in zip(beta[i], beta[j])) for i, j in pairs): v += 1
    print(f"{name} n={n}: |G|={N} exponent D={D} #subgroups={len(subs)} #abelian(H!=1)={len(abel)} #symbols={len(symbols)}")
    print(f"   raw (C) rows = symbols*|G| = {len(symbols)*N}; distinct non-trivial (C) rows = {crow}; (V) rows <= {v}; (B2) rows <= {b2}")
    print(f"   joinStep rounds (known subgroups before round, closure calls): {rounds}; closure calls total = {sum(c for _, c in rounds)}; #cyclic reps = {len(rep_gens)}")
    print(f"   dedup model: {nraw} non-trivial raw (C) rows, {compares} row comparisons in `acc.contains` (estimate, C rows only)")
    print(f"   rows after dropTrivialRows <= {crow + v + b2}  (upper bound: (B2)/(V) rows may coincide or normalise away)")
if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]))
