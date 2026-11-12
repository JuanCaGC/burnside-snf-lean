#!/usr/bin/env python3
"""Independent recomputation of BC_n(G) from the direct definition (TYZ arXiv:2112.12801v1, section 4).

Written from the paper only (review of Nov 2026); it shares no code with scripts/ or with the Julia repo.
Groups are permutation groups; characters are functions H -> Q/Z (Fractions in [0,1)).
Symbols (H, Y, beta): H != 1 abelian, H <= Y <= Z_G(H), beta a multiset of 1..n nonzero characters generating H^.
Relations: (C) for every g in G; (V) b_i + b_j = 0 for some i<j; (B2) for every pair i<j:
  b_i = b_j : (H,Y,beta) = (H,Y,beta minus one copy)                                   (4.1)
  b_i != b_j: (H,Y,beta) = (H,Y,beta_1) + (H,Y,beta_2) [+ (ker(b_i-b_j), Y, beta|ker)]  (4.2)
              the last term only if no b_k lies in <b_i - b_j>.
Output: number of symbols, free rank and invariant factors of Z^symbols / relations (exact integer arithmetic).
"""
import sys, time
from fractions import Fraction as Fr
from itertools import combinations_with_replacement, product
from math import gcd

# ---------- permutation groups ----------
def pmul(a, b):            # (a*b)(i) = a(b(i))
    return tuple(a[i] for i in b)

def pinv(a):
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)

def closure(gens, e):
    seen = {e}
    todo = [e]
    while todo:
        x = todo.pop()
        for g in gens:
            y = pmul(x, g)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return frozenset(seen)

def all_subgroups(G, e):
    """All subgroups, as dict frozenset -> generator tuple (join-closure of cyclic subgroups)."""
    subs = {frozenset([e]): ()}
    frontier = [frozenset([e])]
    while frontier:
        new = []
        for S in frontier:
            gens = subs[S]
            for g in G:
                if g in S:
                    continue
                T = closure(gens + (g,), e)
                if T not in subs:
                    subs[T] = gens + (g,)
                    new.append(T)
        frontier = new
    return subs

def order(g, e):
    k, x = 1, g
    while x != e:
        x = pmul(x, g)
        k += 1
    return k

# ---------- characters ----------
def characters(H, gens, e):
    """All homomorphisms H -> Q/Z for abelian H = <gens>; each as dict element -> Fraction."""
    ords = [order(g, e) for g in gens]
    out = []
    for ks in product(*[range(o) for o in ords]):
        vals = [Fr(k, o) for k, o in zip(ks, ords)]
        val = {e: Fr(0)}
        todo = [e]
        ok = True
        while todo and ok:
            x = todo.pop()
            for g, v in zip(gens, vals):
                y = pmul(x, g)
                w = (val[x] + v) % 1
                if y in val:
                    if val[y] != w:
                        ok = False
                        break
                else:
                    val[y] = w
                    todo.append(y)
        if ok:
            out.append(val)
    assert len(out) == len(H), (len(out), len(H))   # |H^| = |H| for finite abelian H
    return out

def key_of(H):
    return tuple(sorted(H))

def chr_tuple(Hk, val):
    return tuple(val[h] for h in Hk)

def cadd(a, b):
    return tuple((x + y) % 1 for x, y in zip(a, b))

def cneg(a):
    return tuple((-x) % 1 for x in a)

def cspan(chars, zero):
    S = {zero}
    todo = [zero]
    while todo:
        x = todo.pop()
        for c in chars:
            y = cadd(x, c)
            if y not in S:
                S.add(y)
                todo.append(y)
    return S

# ---------- the presentation ----------
def presentation(gens_G, n, conj_all=True):
    e = tuple(range(len(gens_G[0])))
    G = sorted(closure(tuple(gens_G), e))
    subs = all_subgroups(G, e)
    inv = {g: pinv(g) for g in G}
    def is_abelian(S):
        gs = subs[S]
        return all(pmul(a, b) == pmul(b, a) for a in gs for b in gs)
    def centralizer(S):
        gs = subs[S]
        return frozenset(x for x in G if all(pmul(x, g) == pmul(g, x) for g in gs))
    sym_index = {}
    syms = []
    Hs = [S for S in subs if len(S) > 1 and is_abelian(S)]
    for H in Hs:
        Hk = key_of(H)
        Z = centralizer(H)
        Ys = [key_of(Y) for Y in subs if H <= Y <= Z]
        chars = [chr_tuple(Hk, v) for v in characters(H, subs[H], e)]
        zero = tuple(Fr(0) for _ in Hk)
        nz = sorted(c for c in chars if c != zero)
        for r in range(1, n + 1):
            for beta in combinations_with_replacement(nz, r):
                if len(cspan(beta, zero)) != len(Hk):
                    continue
                for Y in Ys:
                    s = (Hk, Y, beta)
                    sym_index[s] = len(syms)
                    syms.append(s)
    rows = set()
    def add_row(d):
        d = {k: v for k, v in d.items() if v != 0}
        if not d:
            return
        items = tuple(sorted(d.items()))
        if items[0][1] < 0:
            items = tuple((k, -v) for k, v in items)
        rows.add(items)
    def acc(d, s, c):
        i = sym_index[s]            # KeyError here = a relation mentions a non-symbol (would be a bug)
        d[i] = d.get(i, 0) + c
    conj_elems = G if conj_all else list(gens_G)
    for s in syms:
        Hk, Y, beta = s
        zero = tuple(Fr(0) for _ in Hk)
        # (C)
        for g in conj_elems:
            gi = inv[g]
            Hc = tuple(sorted(pmul(pmul(g, h), gi) for h in Hk))
            Yc = tuple(sorted(pmul(pmul(g, y), gi) for y in Y))
            pos = {h: i for i, h in enumerate(Hk)}
            # b^g(h') = b(g^-1 h' g)
            bc = tuple(sorted(tuple(b[pos[pmul(pmul(gi, h2), g)]] for h2 in Hc) for b in beta))
            d = {}
            acc(d, s, 1)
            acc(d, (Hc, Yc, bc), -1)
            add_row(d)
        r = len(beta)
        # (V)
        if any(cadd(beta[i], beta[j]) == zero for i in range(r) for j in range(i + 1, r)):
            add_row({sym_index[s]: 1})
        # (B2)
        for i in range(r):
            for j in range(i + 1, r):
                bi, bj = beta[i], beta[j]
                d = {}
                acc(d, s, 1)
                if bi == bj:
                    acc(d, (Hk, Y, beta[:j] + beta[j + 1:]), -1)
                    add_row(d)
                    continue
                delta = cadd(bi, cneg(bj))
                b1 = tuple(sorted(beta[:i] + (delta,) + beta[i + 1:]))
                b2 = tuple(sorted(beta[:j] + (cneg(delta),) + beta[j + 1:]))
                acc(d, (Hk, Y, b1), -1)
                acc(d, (Hk, Y, b2), -1)
                span = cspan([delta], zero)
                if not any(b in span for b in beta):
                    keep = [k for k, h in enumerate(Hk) if delta[k] == 0]
                    Hbar = tuple(Hk[k] for k in keep)
                    bbar = tuple(sorted(tuple(b[k] for k in keep) for b in beta))
                    acc(d, (Hbar, Y, bbar), -1)
                add_row(d)
    return syms, rows

# ---------- exact Smith normal form ----------
def echelon(rows):
    """Integer row echelon basis of the row lattice (dict rows), keyed by leading column."""
    piv = {}
    for items in rows:
        r = dict(items)
        while r:
            c = min(r)
            if c not in piv:
                piv[c] = r
                break
            p = piv[c]
            a, b = p[c], r[c]
            # extended gcd: g = x*a + y*b
            g, x, y = egcd(a, b)
            newp, newr = {}, {}
            for k in set(p) | set(r):
                pk, rk = p.get(k, 0), r.get(k, 0)
                u = x * pk + y * rk
                v = (-b // g) * pk + (a // g) * rk
                if u:
                    newp[k] = u
                if v:
                    newr[k] = v
            piv[c] = newp
            r = newr
    return list(piv.values())

def egcd(a, b):
    if b == 0:
        return (abs(a), 1 if a > 0 else -1, 0)
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        a, x0, y0 = -a, -x0, -y0
    return (a, x0, y0)

def smith_diag(M):
    """Invariant factors (nonzero diagonal of the SNF, with divisibility) of a dense integer matrix."""
    M = [r[:] for r in M if any(r)]
    diag = []
    while M and any(any(r) for r in M):
        while True:
            best = None
            for i, r in enumerate(M):
                for j, x in enumerate(r):
                    if x and (best is None or abs(x) < best[0]):
                        best = (abs(x), i, j)
                        if best[0] == 1:
                            break
                if best and best[0] == 1:
                    break
            _, i, j = best
            M[0], M[i] = M[i], M[0]
            for r in M:
                r[0], r[j] = r[j], r[0]
            p = M[0][0]
            dirty = False
            for r in M[1:]:
                if r[0]:
                    q = r[0] // p
                    if q:
                        for k in range(len(r)):
                            r[k] -= q * M[0][k]
                    if r[0]:
                        dirty = True
            for j2 in range(1, len(M[0])):
                if M[0][j2]:
                    q = M[0][j2] // p
                    if q:
                        for r in M:
                            r[j2] -= q * r[0]
                    if M[0][j2]:
                        dirty = True
            if dirty:
                continue
            bad = None
            for i2 in range(1, len(M)):
                if any(x % p for x in M[i2]):
                    bad = i2
                    break
            if bad is None:
                break
            for k in range(len(M[0])):
                M[0][k] += M[bad][k]
        diag.append(abs(M[0][0]))
        M = [r[1:] for r in M[1:]]
        M = [r for r in M if any(r)]
    # the greedy loop already enforces divisibility of each pivot into the rest
    return diag

def invariants(ncols, rows):
    ech = echelon(rows)
    cols = sorted({k for r in ech for k in r})
    idx = {c: i for i, c in enumerate(cols)}
    M = [[0] * len(cols) for _ in ech]
    for i, r in enumerate(ech):
        for k, v in r.items():
            M[i][idx[k]] = v
    d = smith_diag(M)
    free = ncols - len(d)
    tors = sorted(x for x in d if x > 1)
    return free, tors

# ---------- groups ----------
def perm_from_cycles(n, cycles):
    p = list(range(n))
    for cyc in cycles:
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            p[a] = b
    return tuple(p)

def sym(n):
    return [perm_from_cycles(n, [list(range(n))]), perm_from_cycles(n, [[0, 1]])]

def alt(n):
    return [perm_from_cycles(n, [[0, 1, 2]]), perm_from_cycles(n, [list(range(n))] if n % 2 else [list(range(1, n))])]

def cyc(n):
    return [perm_from_cycles(n, [list(range(n))])]

def dih(n):
    return [perm_from_cycles(n, [list(range(n))]), tuple((-i) % n for i in range(n))]

def c2xs3():
    return [perm_from_cycles(5, [[0, 1, 2]]), perm_from_cycles(5, [[0, 1]]), perm_from_cycles(5, [[3, 4]])]

def heis3():
    pts = [(a, b) for a in range(3) for b in range(3)]
    ix = {p: i for i, p in enumerate(pts)}
    x = tuple(ix[((a + 1) % 3, b)] for a, b in pts)
    y = tuple(ix[(a, (a + b) % 3)] for a, b in pts)
    return [x, y]

def psl27():
    # action on the projective line P^1(F_7): points 0..6 and 7 = infinity
    t = tuple([(z + 1) % 7 for z in range(7)] + [7])
    def s_of(z):
        if z == 7:
            return 0
        if z == 0:
            return 7
        return (-pow(z, -1, 7)) % 7
    return [t, tuple(s_of(z) for z in range(8))]

def asl23():
    # affine group F_3^2 : SL_2(F_3) on the 9 points of the plane
    pts = [(a, b) for a in range(3) for b in range(3)]
    ix = {p: i for i, p in enumerate(pts)}
    tr = tuple(ix[((a + 1) % 3, b)] for a, b in pts)
    m1 = tuple(ix[((a + b) % 3, b)] for a, b in pts)        # [[1,1],[0,1]]
    m2 = tuple(ix[((-b) % 3, a)] for a, b in pts)           # [[0,-1],[1,0]]
    return [tr, m1, m2]

GROUPS = {
    'PSL27': psl27(), 'ASL23': asl23(), 'A6': alt(6), 'S6': sym(6),
    'C3': cyc(3), 'C4': cyc(4), 'C5': cyc(5), 'C2xC2': [perm_from_cycles(4, [[0, 1]]), perm_from_cycles(4, [[2, 3]])],
    'S3': sym(3), 'D4': dih(4), 'D5': dih(5), 'D6': dih(6), 'D7': dih(7), 'D11': dih(11), 'D13': dih(13),
    'S4': sym(4), 'C2xS3': c2xs3(), 'A4': alt(4), 'A5': alt(5), 'S5': sym(5), 'He3': heis3(),
}

def fmt(free, tors):
    parts = []
    if free:
        parts.append('Z^%d' % free)
    from collections import Counter
    for d, k in sorted(Counter(tors).items()):
        parts.append('(Z/%d)^%d' % (d, k) if k > 1 else 'Z/%d' % d)
    return ' x '.join(parts) if parts else '0'

if __name__ == '__main__':
    for arg in sys.argv[1:]:
        name, n = arg.split(':')
        n = int(n)
        t0 = time.time()
        syms, rows = presentation(GROUPS[name], n)
        free, tors = invariants(len(syms), rows)
        print('%-6s n=%d  symbols=%5d  rows(distinct)=%6d  BC = %-28s  [%.1fs]' %
              (name, n, len(syms), len(rows), fmt(free, tors), time.time() - t0), flush=True)
