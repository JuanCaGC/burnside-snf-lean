#!/usr/bin/env python3
"""Task C8 -- THIRD, independent implementation of the direct definition of BC_n(G) (standard library only).

Written from `docs/spec/bc_definition.md` section 1 ALONE (mathematical definition), before looking at the
Julia `bc_direct` source or at the Lean model `SNFCert/BC/*.lean`.

Everything is brute force and deliberately naive:
  * groups are explicit sets of permutations (tuples, 0-based internally, 1-based when printed);
  * subgroups: closure under "add one more element" until stable  (+ an independent count by <= 3-generated subsets);
  * characters of an abelian H: homomorphisms H -> Z/D (D = exponent of G); two enumerations (by generators, and
    by brute force over all functions) which must agree, and #H^vee = |H| is asserted;
  * relations (C) for ALL g, (V), (B2) with the Theta_2 term, exactly as in spec section 1;
  * HNF of the relation lattice (canonical) and Smith form of the cokernel by own integer elimination.

usage:
  audit_bc_py.py symbols GROUP N            # oracle-format symbol lines (sorted) on stdout
  audit_bc_py.py coker GROUP N              # cokernel invariants
  audit_bc_py.py hnf GROUP N                # canonical HNF of the relation lattice, columns = sorted symbol lines
  audit_bc_py.py table                      # all (group, n) of the spec table: #symbols, coker, vs spec/oracle files
  audit_bc_py.py sensitivity                # drop one ingredient at a time (task C8 step 3)
  audit_bc_py.py groupfacts                 # subgroup / abelian-subgroup counts, #H^vee = |H|, exponents (step 4 d,e,f)
GROUP in C3 C4 S3 D5 S4 C2xS3 (C2xS3 = D6 acting on the hexagon, the embedding used by the Julia oracle).
"""
import itertools
import math
import os
import re
import sys
from collections import Counter
from itertools import combinations_with_replacement, product

# ----------------------------------------------------------------------------------------------- groups


def compose(p, q):  # (p o q)(x) = p[q[x]]
    return tuple(p[i] for i in q)


def inverse(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def closure(gens, degree):
    e = tuple(range(degree))
    seen = {e}
    todo = [e]
    gens = list(gens)
    while todo:
        x = todo.pop()
        for g in gens:
            y = compose(x, g)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return frozenset(seen)


class Group:
    def __init__(self, name, elems, degree):
        self.name = name
        self.degree = degree
        self.elems = sorted(elems)
        self.e = tuple(range(degree))
        self.order = len(self.elems)
        self.D = 1
        for g in self.elems:
            self.D = math.lcm(self.D, self.order_of(g))
        self.inv = {g: inverse(g) for g in self.elems}

    def order_of(self, g):
        k, x = 1, g
        while x != self.e:
            x = compose(x, g)
            k += 1
        return k


def make_group(name):
    if name == "C3":
        return Group(name, closure([(1, 2, 0)], 3), 3)
    if name == "C4":
        return Group(name, closure([(1, 2, 3, 0)], 4), 4)
    if name == "S3":
        return Group(name, set(itertools.permutations(range(3))), 3)
    if name == "S4":
        return Group(name, set(itertools.permutations(range(4))), 4)
    if name.startswith("D") and name[1:].isdigit():  # dihedral of the m-gon, order 2m, acting on Z/m
        m = int(name[1:])
        els = {tuple((s * x + k) % m for x in range(m)) for s in (1, -1) for k in range(m)}
        return Group(name, els, m)
    if name == "A4":
        inv = lambda p: sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
        return Group(name, {p for p in itertools.permutations(range(4)) if inv(p) % 2 == 0}, 4)
    if name == "Q8":  # quaternion group, regular representation (degree 8)
        tab = {("1", u): (1, u) for u in "1ijk"}
        tab.update({(u, "1"): (1, u) for u in "ijk"})
        for u in "ijk":
            tab[(u, u)] = (-1, "1")
        tab.update({("i", "j"): (1, "k"), ("j", "k"): (1, "i"), ("k", "i"): (1, "j"),
                    ("j", "i"): (-1, "k"), ("k", "j"): (-1, "i"), ("i", "k"): (-1, "j")})
        els = [(s, u) for s in (1, -1) for u in "1ijk"]
        pos = {e: i for i, e in enumerate(els)}

        def mul(a, b):
            sg, u = tab[(a[1], b[1])]
            return (a[0] * b[0] * sg, u)
        return Group(name, {tuple(pos[mul(a, b)] for b in els) for a in els}, 8)
    if re.fullmatch(r"C\d+(xC\d+)+", name):  # direct product of cyclic groups on disjoint blocks
        ms = [int(x) for x in re.findall(r"C(\d+)", name)]
        deg, gens, off = sum(ms), [], 0
        for m in ms:
            gens.append(tuple(list(range(off)) + [off + (x + 1) % m for x in range(m)] + list(range(off + m, deg))))
            off += m
        return Group(name, closure(gens, deg), deg)
    if name == "C2xS3":  # D6 on the hexagon: x -> +-x + k mod 6  (order 12 = C2 x S3)
        els = {tuple((s * x + k) % 6 for x in range(6)) for s in (1, -1) for k in range(6)}
        return Group(name, els, 6)
    if name == "C2xS3deg5":  # same abstract group, other embedding: S3 on {0,1,2} x C2 on {3,4}
        els = {tuple(list(p) + list(q)) for p in itertools.permutations(range(3))
               for q in [(3, 4), (4, 3)]}
        return Group(name, els, 5)
    raise SystemExit(f"unknown group {name}")


def is_abelian(G, H):
    return all(compose(a, b) == compose(b, a) for a in H for b in H)


def all_subgroups(G):
    """closure: start with {1}, repeatedly add one element to a known subgroup, until nothing new appears."""
    triv = frozenset([G.e])
    subs = {triv}
    todo = [triv]
    while todo:
        K = todo.pop()
        for g in G.elems:
            if g not in K:
                L = closure(list(K) + [g], G.degree)
                if L not in subs:
                    subs.add(L)
                    todo.append(L)
    return subs


def all_subgroups_by_generators(G, k=3):
    """independent method: every subgroup generated by <= k elements (all subgroups here need <= 3)"""
    subs = set()
    for r in range(0, k + 1):
        for gens in itertools.combinations(G.elems, r):
            subs.add(closure(gens, G.degree))
    return subs


def centralizer(G, H):
    return frozenset(g for g in G.elems if all(compose(g, h) == compose(h, g) for h in H))


# ----------------------------------------------------------------------------------------------- characters


def characters(G, H):
    """all homomorphisms H -> Z/D (H abelian), as tuples of values on sorted(H); by generators + BFS."""
    D = G.D
    els = sorted(H)
    gens, cur = [], frozenset([G.e])
    for h in els:
        if h not in cur:
            gens.append(h)
            cur = closure(gens, G.degree)
    cand = [[v for v in range(D) if (G.order_of(g) * v) % D == 0] for g in gens]
    out = set()
    for vals in product(*cand):
        chi = {G.e: 0}
        todo = [G.e]
        ok = True
        while todo and ok:
            h = todo.pop()
            for g, v in zip(gens, vals):
                k = compose(h, g)
                val = (chi[h] + v) % D
                if k in chi:
                    ok &= chi[k] == val
                else:
                    chi[k] = val
                    todo.append(k)
        if ok and len(chi) == len(H) and all(chi[compose(a, b)] == (chi[a] + chi[b]) % D for a in H for b in H):
            out.add(tuple(chi[h] for h in els))
    return sorted(out)


def characters_bruteforce(G, H):
    """all functions H -> Z/D that are additive (tries D^(|H|-1) functions); only for small cases"""
    D = G.D
    els = sorted(H)
    idx = {h: i for i, h in enumerate(els)}
    ie = idx[G.e]
    table = [[idx[compose(a, b)] for b in els] for a in els]
    out = []
    for vals in product(range(D), repeat=len(els) - 1):
        f = list(vals)
        f.insert(ie, 0)
        if all(f[table[i][j]] == (f[i] + f[j]) % D for i in range(len(els)) for j in range(len(els))):
            out.append(tuple(f))
    return sorted(out)


def vadd(a, b, D):
    return tuple((x + y) % D for x, y in zip(a, b))


def vsub(a, b, D):
    return tuple((x - y) % D for x, y in zip(a, b))


def span(vecs, D, n):
    """subgroup of (Z/D)^n generated by vecs"""
    zero = tuple([0] * n)
    seen = {zero}
    todo = [zero]
    while todo:
        x = todo.pop()
        for v in vecs:
            y = vadd(x, v, D)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


# ----------------------------------------------------------------------------------------------- symbols


class Model:
    def __init__(self, G, n):
        self.G, self.n = G, n
        self.subs = sorted(all_subgroups(G), key=lambda K: (len(K), sorted(K)))
        self.chars = {}
        self.symbols = []
        for H in self.subs:
            if len(H) == 1 or not is_abelian(G, H):
                continue
            Hs = tuple(sorted(H))
            ch = characters(G, H)
            assert len(ch) == len(H), (G.name, len(H), len(ch))
            self.chars[Hs] = ch
            nz = [c for c in ch if any(c)]
            Z = centralizer(G, H)
            Ys = [tuple(sorted(Y)) for Y in self.subs if H <= Y <= Z]
            for r in range(1, n + 1):
                for beta in combinations_with_replacement(nz, r):
                    if len(span(beta, G.D, len(Hs))) == len(H):
                        for Y in Ys:
                            self.symbols.append((Hs, Y, tuple(beta)))
        self.index = {s: i for i, s in enumerate(self.symbols)}
        assert len(self.index) == len(self.symbols)

    # -- conjugation
    def conj(self, g, s):
        G = self.G
        H, Y, beta = s
        gi = G.inv[g]
        H2 = tuple(sorted(compose(compose(g, h), gi) for h in H))
        Y2 = tuple(sorted(compose(compose(g, y), gi) for y in Y))
        pos = {h: i for i, h in enumerate(H)}
        beta2 = tuple(sorted(tuple(b[pos[compose(compose(gi, h2), g)]] for h2 in H2) for b in beta))
        return (H2, Y2, beta2)

    def rows(self, C="all", V=True, B41=True, B2neq=True, theta=True, gens=None, theta_cond="restrict", mutant=None, Vdistinct=False):
        G, D = self.G, self.G.D
        rows = []
        idx = self.index
        # (C)
        if C != "none":
            gl = G.elems if C == "all" else gens
            for g in gl:
                for s in self.symbols:
                    t = self.conj(g, s)
                    if t != s:
                        rows.append({idx[s]: 1, idx[t]: -1} if idx[s] != idx[t] else {})
        for s in self.symbols:
            H, Y, beta = s
            r = len(beta)
            # (V)
            if V:
                if any(vadd(beta[i], beta[j], D) == tuple([0] * len(H)) and not (Vdistinct and beta[i] == beta[j])
                       for i in range(r) for j in range(i + 1, r)):
                    rows.append({idx[s]: 1})
            # (B2)
            for i in range(r):
                for j in range(i + 1, r):
                    bi, bj = beta[i], beta[j]
                    if bi == bj:
                        if B41:
                            t = (H, Y, beta[:j] + beta[j + 1:])
                            rows.append(combine([(s, 1), (t, -1)], idx))
                    elif B2neq:
                        delta = vsub(bi, bj, D)
                        b1 = list(beta); b1[i] = delta
                        b2 = list(beta); b2[j] = vsub(bj, bi, D)
                        if mutant == "beta1_plus":        # MUTANT: b_i := b_i + b_j
                            b1[i] = vadd(bi, bj, D)
                        if mutant == "beta2_plus":        # MUTANT: b_j := b_j + b_i
                            b2[j] = vadd(bj, bi, D)
                        t1 = (H, Y, tuple(sorted(b1)))
                        t2 = (H, Y, tuple(sorted(b2)))
                        terms = [(s, 1), (t1, -1), (t2, -1)]
                        if theta:
                            keep = [k for k, d in enumerate(delta) if d == 0]  # ker delta, as positions in H
                            if mutant == "theta_kerbi":   # MUTANT: restrict to ker(b_i) instead of ker(b_i - b_j)
                                keep = [k for k, d in enumerate(bi) if d == 0]
                            restr = [tuple(b[k] for k in keep) for b in beta]
                            if theta_cond == "restrict":
                                cond = all(any(x) for x in restr)  # beta|ker(delta) has no zero entry
                            else:  # "span": no b_k lies in <delta>
                                multiples = span([delta], D, len(H))
                                cond = all(b not in multiples for b in beta)
                            if cond:
                                Hb = tuple(H[k] for k in keep)
                                t3 = (Hb, Y, tuple(sorted(restr)))
                                terms.append((t3, +1 if mutant == "theta_plus" else -1))
                        rows.append(combine(terms, idx))
        return [r for r in rows if r]


def combine(terms, idx):
    d = {}
    for s, c in terms:
        if s not in idx:
            raise KeyError(f"relation mentions a symbol not in the symbol set: {fmt_symbol(s)}")
        d[idx[s]] = d.get(idx[s], 0) + c
    return {k: v for k, v in d.items() if v}


def fmt_perm(p):
    return " ".join(str(x + 1) for x in p)


def fmt_symbol(s):
    H, Y, beta = s
    return ("H=" + ",".join(fmt_perm(p) for p in H) + " | Y=" + ",".join(fmt_perm(p) for p in Y)
            + " | B=" + ",".join(" ".join(map(str, b)) for b in beta))


def symbol_lines(M):
    return [fmt_symbol(s) for s in M.symbols]


# ----------------------------------------------------------------------------------------------- linear algebra


def hnf(rows, ncols):
    """canonical row HNF of the lattice spanned by sparse rows (list of dict col->int). Returns list of dense rows."""
    basis = {}
    for sr in rows:
        r = [0] * ncols
        for c, v in sr.items():
            r[c] = v
        while True:
            c = next((k for k, x in enumerate(r) if x), None)
            if c is None:
                break
            if c not in basis:
                if r[c] < 0:
                    r = [-x for x in r]
                basis[c] = r
                break
            a = basis[c]
            while r[c] != 0:
                q = a[c] // r[c]
                a = [x - q * y for x, y in zip(a, r)]
                a, r = r, a
            if a[c] < 0:
                a = [-x for x in a]
            basis[c] = a
    cols = sorted(basis)
    for c in cols:  # reduce above
        for c2 in cols:
            if c2 < c:
                q = basis[c2][c] // basis[c][c]
                if q:
                    basis[c2] = [x - q * y for x, y in zip(basis[c2], basis[c])]
    return [basis[c] for c in cols]


def diag_entries(M, ncols):
    """diagonalise the integer matrix M (dense, list of rows) by row/column ops; return nonzero diagonal entries."""
    M = [list(r) for r in M]
    m = len(M)
    diag = []
    t = 0
    while t < min(m, ncols):
        best = None
        for i in range(t, m):
            for j in range(t, ncols):
                if M[i][j] and (best is None or abs(M[i][j]) < best[0]):
                    best = (abs(M[i][j]), i, j)
        if best is None:
            break
        _, i, j = best
        M[t], M[i] = M[i], M[t]
        for row in M:
            row[t], row[j] = row[j], row[t]
        while True:
            p = M[t][t]
            changed = False
            for i in range(t + 1, m):
                if M[i][t]:
                    q = M[i][t] // p
                    M[i] = [x - q * y for x, y in zip(M[i], M[t])]
                    if M[i][t]:
                        M[t], M[i] = M[i], M[t]
                        changed = True
                        break
            if changed:
                continue
            for j in range(t + 1, ncols):
                if M[t][j]:
                    q = M[t][j] // p
                    for row in M[t:]:
                        row[j] -= q * row[t]
                    if M[t][j]:
                        for row in M:
                            row[t], row[j] = row[j], row[t]
                        changed = True
                        break
            if not changed:
                break
        diag.append(abs(M[t][t]))
        t += 1
    return diag


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def coker_invariants(rows, ncols):
    H = hnf(rows, ncols)
    d = diag_entries(H, ncols)
    free = ncols - len(d)
    # primary decomposition -> invariant factors
    prim = {}
    for x in d:
        for p, e in factor(x).items():
            prim.setdefault(p, []).append(p ** e)
    k = max((len(v) for v in prim.values()), default=0)
    inv = []
    for i in range(k):
        x = 1
        for p, v in prim.items():
            v = sorted(v, reverse=True)
            if i < len(v):
                x *= v[i]
        inv.append(x)
    inv = sorted(inv)
    return free, inv


def fmt_coker(free, inv):
    parts = []
    if free:
        parts.append("Z" if free == 1 else f"Z^{free}")
    c = Counter(inv)
    for q in sorted(c):
        parts.append(f"Z/{q}" if c[q] == 1 else f"(Z/{q})^{c[q]}")
    return " x ".join(parts) if parts else "0"


def coker(G, n, **kw):
    M = Model(G, n)
    gens = kw.pop("gens", None)
    rows = M.rows(gens=gens, **kw)
    free, inv = coker_invariants(rows, len(M.symbols))
    return M, rows, free, inv


def generating_set(G):
    gens, cur = [], frozenset([G.e])
    for g in G.elems:
        if g not in cur:
            gens.append(g)
            cur = closure(gens, G.degree)
    return gens


# ----------------------------------------------------------------------------------------------- reports

SPEC = {  # spec section 3 (symbol count, coker as printed by fmt_coker)
    ("C3", 2): (5, "Z"), ("C3", 3): (9, "0"), ("C4", 2): (11, "Z"), ("S3", 2): (11, "Z/2"),
    ("S3", 3): (18, "0"), ("D5", 2): (24, "(Z/2)^2"), ("S4", 2): (107, "(Z/2)^3"),
    ("C2xS3", 2): (68, "(Z/2)^5 x Z/4"),
}
ORACLE = {("C3", 2): "C3_n2", ("S3", 2): "S3_n2", ("S3", 3): "S3_n3", ("S4", 2): "S4_n2", ("C2xS3", 2): "C2xS3_n2"}


def read_oracle(suffix):
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "certs", "oracle",
                        f"direct_symbols_{suffix}.txt")
    return [ln.rstrip("\n") for ln in open(path) if ln.strip() and not ln.startswith("#")]


def cmd_table():
    print(f"{'group':7} n  #sym  coker                       spec#  spec-coker           oracle-symbols")
    for (g, n), (cnt, ck) in SPEC.items():
        G = make_group(g)
        M, rows, free, inv = coker(G, n)
        mine = fmt_coker(free, inv)
        orc = "-"
        if (g, n) in ORACLE:
            orc = "EQUAL" if Counter(symbol_lines(M)) == Counter(read_oracle(ORACLE[(g, n)])) else "DIFFERENT"
        print(f"{g:7} {n}  {len(M.symbols):4}  {mine:27} {cnt:5}  {ck:20} {orc}   "
              f"[{'OK' if (len(M.symbols), mine) == (cnt, ck) else 'MISMATCH'}] rows={len(rows)}")


VARIANTS = [
    ("full definition", {}),
    ("no (C)", dict(C="none")),
    ("(C) only for generators of G", dict(C="gens")),
    ("no (V)", dict(V=False)),
    ("(V) only if b_i != b_j  [positions vs values]", dict(Vdistinct=True)),
    ("no (4.1)  [b_i = b_j]", dict(B41=False)),
    ("(B2) b_i != b_j case dropped", dict(B2neq=False)),
    ("(B2) without Theta_2  [= BC']", dict(theta=False)),
    ("no (B2) at all", dict(B41=False, B2neq=False)),
]


def cmd_sensitivity(cases):
    print("| group | n | #sym | " + " | ".join(v for v, _ in VARIANTS) + " |")
    print("|---|---|---|" + "---|" * len(VARIANTS))
    summary = {v: [] for v, _ in VARIANTS}
    for g, n in cases:
        G = make_group(g)
        M = Model(G, n)
        cells, base = [], None
        for name, kw in VARIANTS:
            kw = dict(kw)
            gens = generating_set(G) if kw.get("C") == "gens" else None
            rows = M.rows(gens=gens, **kw)
            free, inv = coker_invariants(rows, len(M.symbols))
            txt = fmt_coker(free, inv)
            if base is None:
                base = txt
            summary[name].append(txt != base)
            cells.append(txt if name == "full definition" else (txt if txt != base else f"= ({txt})"))
        print(f"| {g} | {n} | {len(M.symbols)} | " + " | ".join(cells) + " |")
    print()
    for name, ch in summary.items():
        if name != "full definition":
            print(f"- `{name}`: changes the group in {sum(ch)} of {len(ch)} cases")


def cmd_theta():
    """does Theta_2 change the ROW LATTICE (not only the cokernel)?  compare canonical HNFs"""
    print("group  n  #sym  lattice(full)==lattice(no Theta_2)?  coker equal?  #Theta rows")
    for g, n in [("S3", 2), ("S3", 3), ("D5", 2), ("S4", 2), ("S4", 3), ("C2xS3", 2), ("C2xC2", 2), ("C2xC2", 3),
                 ("C3xC3", 2), ("C2xC4", 2), ("D4", 2), ("Q8", 2), ("A4", 2), ("C2xC2xC2", 2)]:
        G = make_group(g)
        M = Model(G, n)
        r1, r2 = M.rows(), M.rows(theta=False)
        h1, h2 = hnf(r1, len(M.symbols)), hnf(r2, len(M.symbols))
        c1, c2 = coker_invariants(r1, len(M.symbols)), coker_invariants(r2, len(M.symbols))
        ntheta = sum(1 for x, y in zip(r1, r2) if x != y) if len(r1) == len(r2) else "?"
        print(f"{g:8} {n} {len(M.symbols):5}  lattice equal: {h1 == h2!s:5}   coker equal: {c1 == c2!s:5}   "
              f"({fmt_coker(*c1)} vs {fmt_coker(*c2)})  rows {len(r1)} vs {len(r2)}")


def cmd_thetacond():
    """attack (c): 'some b_k in <delta>'  vs  'beta|ker(delta) has a zero entry' -- same relation rows?"""
    bad = 0
    for g, n in [("S3", 2), ("S3", 3), ("C3", 3), ("C4", 3), ("D5", 2), ("D5", 3), ("S4", 2), ("S4", 3), ("C2xS3", 2),
                 ("C2xS3", 3), ("C2xC2", 3), ("C3xC3", 3), ("C2xC4", 3), ("D4", 3), ("Q8", 3), ("A4", 3), ("C2xC2xC2", 3)]:
        M = Model(make_group(g), n)
        r1, r2 = M.rows(theta_cond="restrict"), M.rows(theta_cond="span")
        same = r1 == r2
        bad += not same
        print(f"{g:9} n={n}: rows identical (as lists): {same}   #symbols={len(M.symbols)} #rows={len(r1)}")
    print("TOTAL disagreements:", bad)


MUTANTS = ["theta_plus", "theta_kerbi", "beta1_plus", "beta2_plus"]


def cmd_mutants():
    """Do wrong versions of the relations change (i) the cokernel, (ii) the row lattice?  (undetected = weak test)"""
    cases = [("C3", 2), ("S3", 2), ("S3", 3), ("D5", 2), ("S4", 2), ("C2xS3", 2), ("C2xC2", 2), ("C3xC3", 2), ("C2xC4", 2),
             ("D4", 2), ("A4", 2)]
    print("mutant | " + " | ".join(f"{g} n={n}" for g, n in cases))
    out = {m: [] for m in MUTANTS}
    for g, n in cases:
        M = Model(make_group(g), n)
        base = M.rows()
        hb, cb = hnf(base, len(M.symbols)), coker_invariants(base, len(M.symbols))
        for m in MUTANTS:
            try:
                r = M.rows(mutant=m)
            except KeyError:
                out[m].append("not a symbol")
                continue
            h, c = hnf(r, len(M.symbols)), coker_invariants(r, len(M.symbols))
            out[m].append(("lattice+coker differ" if c != cb else "coker same, lattice differs") if h != hb else "NOT DETECTED")
    for m in MUTANTS:
        print(f"{m} | " + " | ".join(out[m]))


def cmd_cyclic():
    """BC_n(C_p), p prime (informational: torsion for p >= 7?)"""
    for p in (3, 5, 7, 11, 13):
        G = Group(f"C{p}", closure([tuple((x + 1) % p for x in range(p))], p), p)
        for n in (2, 3):
            M = Model(G, n)
            print(f"BC_{n}(C{p}): {len(M.symbols)} symbols, coker = {fmt_coker(*coker_invariants(M.rows(), len(M.symbols)))}")


def cmd_groupfacts():
    for g in ["C3", "C4", "S3", "D5", "S4", "C2xS3", "C2xS3deg5"]:
        G = make_group(g)
        subs = all_subgroups(G)
        subs2 = all_subgroups_by_generators(G, 3 if G.order > 12 else 4)
        ab = [H for H in subs if is_abelian(G, H)]
        okch = True
        bf = 0
        for H in ab:
            c1 = characters(G, H)
            okch &= len(c1) == len(H)
            if len(H) <= 6 and G.D ** (len(H) - 1) <= 120000:
                okch &= c1 == characters_bruteforce(G, H)
                bf += 1
        sizes = Counter(len(H) for H in subs)
        print(f"{g:10} |G|={G.order:3} D(exponent)={G.D:3} #subgroups={len(subs):3} "
              f"(by <=k generators: {len(subs2)}) #abelian={len(ab):3} orders={dict(sorted(sizes.items()))} "
              f"#H^vee=|H| & brute-force-agree for {bf}/{len(ab)}: {okch}")


def main():
    a = sys.argv[1:]
    if not a:
        print(__doc__)
        return
    if a[0] == "table":
        cmd_table()
    elif a[0] == "sensitivity":
        cases = [("C3", 2), ("C3", 3), ("C4", 2), ("C4", 3), ("S3", 2), ("S3", 3), ("D5", 2), ("D5", 3),
                 ("S4", 2), ("C2xS3", 2)]
        cmd_sensitivity(cases)
    elif a[0] == "sensitivity-extra":  # extra groups with non-cyclic abelian subgroups, where Theta_2 can matter
        cases = [(g, n) for g in ["C2xC2", "C3xC3", "C2xC4", "D4", "Q8", "A4", "C2xC2xC2"] for n in (2, 3)]
        cmd_sensitivity(cases)
    elif a[0] == "cyclic":
        cmd_cyclic()
    elif a[0] == "mutants":
        cmd_mutants()
    elif a[0] == "thetacond":
        cmd_thetacond()
    elif a[0] == "theta":
        cmd_theta()
    elif a[0] == "groupfacts":
        cmd_groupfacts()
    elif a[0] in ("symbols", "coker", "hnf"):
        G, n = make_group(a[1]), int(a[2])
        M = Model(G, n)
        if a[0] == "symbols":
            print("\n".join(symbol_lines(M)))
        elif a[0] == "coker":
            rows = M.rows()
            print(fmt_coker(*coker_invariants(rows, len(M.symbols))), f"({len(M.symbols)} symbols, {len(rows)} rows)")
        else:
            order = sorted(range(len(M.symbols)), key=lambda i: fmt_symbol(M.symbols[i]))
            rows = [{order.index(c): v for c, v in r.items()} for r in M.rows()]
            for r in hnf(rows, len(order)):
                print(" ".join(map(str, r)))
    else:
        print(__doc__)


if __name__ == "__main__":
    main()
