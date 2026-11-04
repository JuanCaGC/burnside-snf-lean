#!/usr/bin/env python3
"""Task R3 -- BC_n(G) via Theorem 5.2 of Tschinkel-Yang-Zhang (arXiv:2112.12801).  Standard library only.

    BC_n(G)  =  (+)_{[H,Y]}  B_n(H) / (C_(H,Y))                       (Theorem 5.2, Lemma 5.1)

* [H,Y]: G-conjugacy classes of pairs (H,Y), H <= G abelian, H != 1, H <= Y <= Z_G(H).
* B_n(H): free abelian group on multisets (b_1..b_n) of characters of H (zeros allowed as padding) that
  generate H^vee, modulo the identities of the proof of Lemma 5.1 (the *operative* form of relation (B)):
      (dup) (b,b,rest) = (0,b,rest)            b != 0
      (V)   (b_1,..,b_n) = 0                   if b_i + b_j = 0 for two positions i != j, both b_i, b_j != 0
      (B)   beta = beta_1 + beta_2             b_i != b_j both non-zero; beta_1: b_i := b_i - b_j,
                                               beta_2: b_j := b_j - b_i
* (C_(H,Y)): beta = beta^a for a in the image A of N_G(H) n N_G(Y) in Aut(H).
All integer linear algebra is exact (python ints); there is no floating point anywhere in the algebra.

The ONLY inputs are the group (multiplication table, see bc_groups.py); nothing is read from Julia/GAP.

usage:  bc52.py GROUP N [N ...]          e.g.  bc52.py S4 2 3      bc52.py C2xS3 2 --classes
"""
import heapq
import itertools
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction

from bc_groups import Group, make_group  # noqa: F401  (make_group re-exported)


# ============================================================================================ integer linear algebra
def snf_diag(rows):
    """Nonzero diagonal entries d_1..d_k of a Smith-type diagonalisation of the integer matrix whose rows are the
    sparse dicts `rows` (col -> int).  The cokernel on those columns is  Z^(ncols-k) (+) sum Z/d_i.  The d_i are NOT
    normalised to a divisibility chain (the primary decomposition of the cokernel is what we need)."""
    rows = [dict(r) for r in rows if r]
    diag = []
    while rows:
        best = None
        for ri, r in enumerate(rows):
            for c, v in r.items():
                a = abs(v)
                if best is None or a < best[0]:
                    best = (a, ri, c)
                    if a == 1:
                        break
            if best[0] == 1:
                break
        _, ri, c = best
        while True:
            pr = rows[ri]
            p = pr[c]
            swapped = False
            for rj, r in enumerate(rows):
                if rj == ri:
                    continue
                v = r.get(c)
                if v is None:
                    continue
                q = v // p
                if q:
                    for c2, v2 in pr.items():
                        nv = r.get(c2, 0) - q * v2
                        if nv:
                            r[c2] = nv
                        else:
                            r.pop(c2, None)
                if c in r:  # nonzero remainder, |remainder| < |p|: it becomes the pivot row
                    ri = rj
                    swapped = True
                    break
            if swapped:
                continue
            pr = rows[ri]
            p = pr[c]
            minc, mina = None, None
            for c2 in list(pr):  # column operations: only the pivot row is affected (column c has a single entry)
                if c2 == c:
                    continue
                v = pr[c2]
                nv = v - (v // p) * p
                if nv:
                    pr[c2] = nv
                    if mina is None or abs(nv) < mina:
                        minc, mina = c2, abs(nv)
                else:
                    del pr[c2]
            if minc is None:
                break
            c = minc
        diag.append(abs(rows[ri][c]))
        rows.pop(ri)
        rows = [r for r in rows if r]
    return diag


def coker_of_rows(nvars, rows):
    """Cokernel Z^nvars / rowspan(rows).  Returns (free_rank, [d > 1, ...]) with
    coker = Z^free (+) sum Z/d.  Unit-pivot sparse elimination first, then `snf_diag` on the remainder."""
    R = {}
    colrows = defaultdict(set)
    for i, r in enumerate(rows):
        r = {k: v for k, v in r.items() if v}
        if r:
            R[i] = r
            for c in r:
                colrows[c].add(i)
    heap = [(len(r), i) for i, r in R.items()]
    heapq.heapify(heap)
    stalled = set()
    npiv = 0
    while heap:
        L, i = heapq.heappop(heap)
        r = R.get(i)
        if r is None:
            continue
        if len(r) != L:
            heapq.heappush(heap, (len(r), i))
            continue
        best = None
        for c, v in r.items():
            if v == 1 or v == -1:
                k = len(colrows[c])
                if best is None or k < best[0]:
                    best = (k, c)
                    if k == 1:
                        break
        if best is None:
            stalled.add(i)
            continue
        c = best[1]
        pv = r[c]
        del R[i]
        for c2 in r:
            colrows[c2].discard(i)
        for j in list(colrows[c]):
            rj = R[j]
            f = rj[c] * pv  # pv = +-1
            for c2, v2 in r.items():
                nv = rj.get(c2, 0) - f * v2
                if nv:
                    if c2 not in rj:
                        colrows[c2].add(j)
                    rj[c2] = nv
                elif c2 in rj:
                    del rj[c2]
                    colrows[c2].discard(j)
            stalled.discard(j)
            heapq.heappush(heap, (len(rj), j))
        npiv += 1
    rest = [r for r in R.values() if r]
    d = snf_diag(rest)
    free = nvars - npiv - len(d)
    return free, [x for x in d if x > 1]


# ============================================================================================ invariants of abelian groups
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


def primary(diag):
    """list of d  ->  Counter {prime power: multiplicity}"""
    c = Counter()
    for d in diag:
        for p, e in factor(d).items():
            c[p ** e] += 1
    return c


def invariant_factors(prim):
    """Counter of prime powers -> list of invariant factors (ascending, each dividing the next)"""
    byp = defaultdict(list)
    for q, mult in prim.items():
        p = next(iter(factor(q)))
        byp[p].extend([q] * mult)
    k = max((len(v) for v in byp.values()), default=0)
    inv = [1] * k
    for p, v in byp.items():
        v = sorted(v, reverse=True)
        for i, q in enumerate(v):
            inv[k - 1 - i] *= q  # largest power goes to the last (largest) invariant factor
    return inv


def fmt_prim(free, prim):
    """paper notation: (Z/2)^5 x Z/4 x Z^3 ; 0 for the trivial group"""
    parts = []
    for q in sorted(prim, key=lambda q: (next(iter(factor(q))), q)):
        parts.append(f"Z/{q}" if prim[q] == 1 else f"(Z/{q})^{prim[q]}")
    if free:
        parts.append("Z" if free == 1 else f"Z^{free}")
    return " x ".join(parts) if parts else "0"


class AbGroup:
    """finitely generated abelian group Z^free (+) torsion (primary: Counter {prime power: mult})"""

    def __init__(self, free=0, prim=None):
        self.free = free
        self.prim = Counter(prim or {})

    def __add__(self, other):
        return AbGroup(self.free + other.free, self.prim + other.prim)

    def is_zero(self):
        return self.free == 0 and not self.prim

    def key(self):
        return (self.free, tuple(sorted(self.prim.items())))

    def __eq__(self, other):
        return self.key() == other.key()

    def __hash__(self):
        return hash(self.key())

    def invariants(self):
        return invariant_factors(self.prim)

    def __str__(self):
        return fmt_prim(self.free, self.prim)

    __repr__ = __str__


# ============================================================================================ subgroups of G (bitmasks)
class Sub:
    """subgroup as (mask, sorted element tuple, generator list)"""
    __slots__ = ("mask", "elems", "gens")

    def __init__(self, mask, elems, gens):
        self.mask, self.elems, self.gens = mask, elems, gens


def mask_of(elems):
    m = 0
    for x in elems:
        m |= 1 << x
    return m


class Ctx:
    """per-group precomputation shared by all (H,Y) computations"""

    def __init__(self, G):
        self.G = G
        N = G.n
        self.ord = G.orders()
        self.cyc_mask = []
        self.cyc_reps = []
        seen = set()
        for g in range(N):
            els = [0]
            x = g
            while x != 0:
                els.append(x)
                x = G.mul[x][g]
            mk = mask_of(els)
            self.cyc_mask.append(mk)
            if mk not in seen:
                seen.add(mk)
                self.cyc_reps.append(g)
        self.cyc_reps = [g for g in self.cyc_reps if g != 0]

    def conj_elems(self, g, elems):
        m, inv = self.G.mul, self.G.inv
        gi = inv[g]
        mg = m[g]
        return [m[mg[h]][gi] for h in elems]

    def conj_mask(self, g, elems):
        return mask_of(self.conj_elems(g, elems))

    def centralizer(self, gens):
        m = self.G.mul
        return [g for g in range(self.G.n) if all(m[g][h] == m[h][g] for h in gens)]

    def abelian_subgroups(self):
        """all non-trivial abelian subgroups, as dict mask -> Sub"""
        G, m = self.G, self.G.mul
        triv = Sub(1, (0,), [])
        found = {1: triv}
        todo = [triv]
        out = {}
        while todo:
            H = todo.pop()
            C = self.centralizer(H.gens)
            Cset = set(C)
            for g in self.cyc_reps:
                if g not in Cset:
                    continue
                cm = self.cyc_mask[g]
                if cm & ~H.mask == 0:
                    continue
                ce = self._cyc_elems(g)
                els = {m[h][c] for h in H.elems for c in ce}
                mk = mask_of(els)
                if mk not in found:
                    S = Sub(mk, tuple(sorted(els)), H.gens + [g])
                    found[mk] = S
                    out[mk] = S
                    todo.append(S)
        return out

    def _cyc_elems(self, g):
        m = self.G.mul
        els, x = [0], g
        while x != 0:
            els.append(x)
            x = m[x][g]
        return els

    def subgroups_between(self, H, Zset):
        """all subgroups K with H <= K <= Z (Z given as set of elements), as dict mask -> Sub"""
        reps = [g for g in self.cyc_reps if g in Zset]
        found = {H.mask: H}
        todo = [H]
        while todo:
            K = todo.pop()
            for g in reps:
                if self.cyc_mask[g] & ~K.mask == 0:
                    continue
                els = self.G.closure(K.gens + [g])
                mk = mask_of(els)
                if mk not in found:
                    S = Sub(mk, tuple(sorted(els)), K.gens + [g])
                    found[mk] = S
                    todo.append(S)
        return found


# ============================================================================================ structure of an abelian H
def pow_elem(G, g, k):
    return G.power(g, k)


def decompose_abelian(G, Helems, ctx=None):
    """Return (zs, qs, expo): zs = generators z_j of H with orders q_j = prime powers, H = (+) <z_j>;
    expo = dict element -> exponent tuple (e_j mod q_j).  Canonical order: by (prime, q)."""
    m = G.mul
    o = G.orders()
    order_sorted = sorted(Helems, key=lambda x: -o[x])
    gens, cur = [], {0}
    for h in order_sorted:
        if h not in cur:
            gens.append(h)
            cur = G.closure(gens)
            if len(cur) == len(Helems):
                break
    k = len(gens)
    ords = [o[g] for g in gens]
    # relation lattice of Z^k -> H
    rels = []
    powtab = [[0] * ords[i] for i in range(k)]
    for i in range(k):
        x = 0
        for e in range(ords[i]):
            powtab[i][e] = x
            x = m[x][gens[i]]
    for es in itertools.product(*[range(d) for d in ords]):
        x = 0
        for i, e in enumerate(es):
            x = m[x][powtab[i][e]]
        if x == 0 and any(es):
            rels.append(list(es))
    for i in range(k):
        r = [0] * k
        r[i] = ords[i]
        rels.append(r)
    A, W = _snf_with_V(rels, k)
    ys = []
    ds = []
    for j in range(k):
        # y_j = prod_i gens[i]^V[i][j]
        y = 0
        for i in range(k):
            y = m[y][G.power(gens[i], W[j][i] % ords[i])]
        ys.append(y)
        ds.append(abs(A[j]))
    zs, qs = [], []
    for y, d in zip(ys, ds):
        if d == 1:
            continue
        assert o[y] == d, (o[y], d)
        for p, e in factor(d).items():
            q = p ** e
            zs.append(G.power(y, d // q))
            qs.append(q)
    order = sorted(range(len(zs)), key=lambda i: (next(iter(factor(qs[i]))), qs[i]))
    zs = [zs[i] for i in order]
    qs = [qs[i] for i in order]
    expo = {}
    for es in itertools.product(*[range(q) for q in qs]):
        x = 0
        for z, e in zip(zs, es):
            x = m[x][G.power(z, e)]
        expo[x] = es
    assert len(expo) == len(Helems) == math.prod(qs) if qs else len(Helems) == 1, "bad decomposition"
    return zs, qs, expo


def _snf_with_V(rels, k):
    """Diagonalise the lattice spanned by `rels` (rows, length k, full rank) by row operations and column
    operations.  Returns (diag, W): the relation lattice, written in the new generators
    y_j = sum_i W[j][i] g_i, is generated by diag_j * e_j  (W = V^{-1} where V records the column operations)."""
    A = [r[:] for r in rels]
    W = [[int(i == j) for j in range(k)] for i in range(k)]

    def colop_swap(a, b):
        for r in A:
            r[a], r[b] = r[b], r[a]
        W[a], W[b] = W[b], W[a]

    def colop_add(dst, src, q):  # col_dst -= q*col_src   (V <- V E);  W = V^-1 <- E^-1 W:  row_src += q*row_dst
        for r in A:
            r[dst] -= q * r[src]
        for c in range(k):
            W[src][c] += q * W[dst][c]

    for t in range(k):
        while True:
            best = None
            for i in range(t, len(A)):
                for j in range(t, k):
                    if A[i][j] and (best is None or abs(A[i][j]) < best[0]):
                        best = (abs(A[i][j]), i, j)
            assert best is not None, "relation lattice not of full rank"
            _, i, j = best
            A[t], A[i] = A[i], A[t]
            if j != t:
                colop_swap(t, j)
            p = A[t][t]
            done = True
            for i in range(t + 1, len(A)):
                if A[i][t]:
                    q = A[i][t] // p
                    A[i] = [a - q * b for a, b in zip(A[i], A[t])]
                    if A[i][t]:
                        done = False
            for j in range(t + 1, k):
                if A[t][j]:
                    q = A[t][j] // p
                    colop_add(j, t, q)
                    if A[t][j]:
                        done = False
            if done:
                break
        A = [A[t2] for t2 in range(t + 1)] + [r for r in A[t + 1:] if any(r)]
    return [A[j][j] for j in range(k)], W


# ============================================================================================ the class data
class ClassData:
    """one conjugacy class [H,Y]"""

    def __init__(self, Hsize, Ysize, qs, auts, nstab, Hgens):
        self.Hsize, self.Ysize, self.qs = Hsize, Ysize, tuple(qs)
        self.auts = auts  # frozenset of automorphisms (tuple of exponent rows)
        self.nstab = nstab
        self.Hgens = Hgens


def classes_HY(G, ctx=None, verbose=False, ab=None):
    """Enumerate the conjugacy classes [H,Y] (Theorem 5.2).  Returns a list of ClassData."""
    ctx = ctx or Ctx(G)
    m = G.mul
    ab = ab if ab is not None else ctx.abelian_subgroups()
    gensG = G.generating_set()
    # G-conjugacy classes of abelian subgroups (union-find over conjugation by generators of G)
    parent = {mk: mk for mk in ab}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for mk, S in ab.items():
        for g in gensG:
            k2 = ctx.conj_mask(g, S.elems)
            ra, rb = find(mk), find(k2)
            if ra != rb:
                parent[max(ra, rb)] = min(ra, rb)
    reps = sorted({find(mk) for mk in ab})
    out = []
    for hm in reps:
        H = ab[hm]
        Nelems = [g for g in range(G.n) if ctx.conj_mask(g, H.elems) == H.mask]
        Zelems = ctx.centralizer(H.gens)
        zs, qs, expo = decompose_abelian(G, H.elems, ctx)
        Ys = ctx.subgroups_between(H, set(Zelems))
        # N-orbits on the Y's (union-find with generators of N)
        Ngens = _gens_of(G, Nelems)
        yp = {mk: mk for mk in Ys}

        def yfind(x):
            while yp[x] != x:
                yp[x] = yp[yp[x]]
                x = yp[x]
            return x
        for mk, Y in Ys.items():
            for g in Ngens:
                k2 = ctx.conj_mask(g, Y.elems)
                ra, rb = yfind(mk), yfind(k2)
                if ra != rb:
                    yp[max(ra, rb)] = min(ra, rb)
        for ym in sorted({yfind(mk) for mk in Ys}):
            Y = Ys[ym]
            stab = [g for g in Nelems if ctx.conj_mask(g, Y.elems) == Y.mask]
            auts = set()
            for g in stab:
                gi = G.inv[g]
                rows = []
                for z in zs:
                    rows.append(expo[m[m[gi][z]][g]])  # alpha_g(z) = g^-1 z g
                auts.add(tuple(rows))
            out.append(ClassData(len(H.elems), len(Y.elems), qs, frozenset(auts), len(stab), [G_el for G_el in zs]))
    return out


def _gens_of(G, elems):
    gens, cur = [], {0}
    for g in elems:
        if g not in cur:
            gens.append(g)
            cur = G.closure(gens)
            if len(cur) == len(elems):
                break
    return gens


# ============================================================================================ B_n(H)/(A)
_CACHE = {}


class OverLimit(Exception):
    """a B_n(H) computation exceeded its time limit (SIGALRM) or memory"""


def _alarm_handler(signum, frame):
    raise OverLimit("time limit")


def with_limit(seconds, fn, *a, **kw):
    """run fn(*a, **kw); return None if it takes more than `seconds` (Unix SIGALRM) or runs out of memory"""
    import signal
    if not seconds:
        return fn(*a, **kw)
    old = signal.signal(signal.SIGALRM, _alarm_handler)
    signal.alarm(int(seconds))
    try:
        return fn(*a, **kw)
    except (OverLimit, MemoryError):
        return None
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)


class Chars:
    """H^vee for H = (+) Z/q_j: characters as vectors c, c(z_j) = exp(2 pi i c_j/q_j); ids 0..m-1 (0 = trivial)"""

    def __init__(self, qs):
        self.qs = tuple(qs)
        self.vecs = list(itertools.product(*[range(q) for q in qs])) if qs else [()]
        self.m = len(self.vecs)
        self.id = {v: i for i, v in enumerate(self.vecs)}
        assert self.id[tuple(0 for _ in qs)] == 0
        m = self.m
        qs_ = self.qs
        self.add = [[self.id[tuple((a + b) % q for a, b, q in zip(u, w, qs_))] for w in self.vecs] for u in self.vecs]
        self.neg = [self.id[tuple((-a) % q for a, q in zip(u, qs_))] for u in self.vecs]
        self.sub = [[self.add[a][self.neg[b]] for b in range(m)] for a in range(m)]
        # prime-order elements x of H (one per cyclic subgroup): a character generates iff each such x is seen
        self.gen_mask = self._gen_masks()
        self.full = (1 << len(self._xs)) - 1

    def _gen_masks(self):
        qs = self.qs
        L = math.lcm(*qs) if qs else 1
        xs = []
        seen = set()
        for e in itertools.product(*[range(q) for q in qs]):
            if not any(e):
                continue
            # order of e
            o = 1
            for ei, q in zip(e, qs):
                o = math.lcm(o, q // math.gcd(ei, q))
            if len(factor(o)) == 1 and next(iter(factor(o).values())) == 1:
                # cyclic subgroup of prime order generated by e; canonical rep: smallest multiple
                cyc = frozenset(tuple((k * ei) % q for ei, q in zip(e, qs)) for k in range(1, o))
                if cyc not in seen:
                    seen.add(cyc)
                    xs.append(e)
        self._xs = xs
        masks = []
        for v in self.vecs:
            mk = 0
            for bit, x in enumerate(xs):
                # c(x) = sum c_j x_j / q_j  in Q/Z
                s = sum(Fraction(cj * xj, q) for cj, xj, q in zip(v, x, qs))
                if s.denominator != 1:
                    mk |= 1 << bit
            masks.append(mk)
        return masks

    def apply_aut(self, rows):
        """character action of the automorphism alpha (alpha(z_j) = sum_i rows[j][i] z_i):
        (b^alpha)(z_j) = b(alpha z_j).  Returns the permutation of character ids (exact integer arithmetic)."""
        qs = self.qs
        k = len(qs)
        L = math.lcm(*qs)
        perm = []
        for v in self.vecs:
            w = []
            for j in range(k):
                num = sum(v[i] * rows[j][i] * (L // qs[i]) for i in range(k)) * qs[j]
                assert num % L == 0, "automorphism not compatible with orders"
                w.append((num // L) % qs[j])
            perm.append(self.id[tuple(w)])
        return perm


_CHARS = {}


def chars_of(qs):
    qs = tuple(qs)
    if qs not in _CHARS:
        _CHARS[qs] = Chars(qs)
    return _CHARS[qs]


def prank(qs):
    c = Counter(next(iter(factor(q))) for q in qs)
    return max(c.values()) if c else 0


def multiset_count(m, n):
    return math.comb(m + n - 1, n)


def bn_quotient(qs, n, auts, budget=30000, want_rows=False):
    """B_n(H)/(C) for H = (+) Z/q_j and the group A of automorphisms `auts` (set of exponent-row tuples).
    Returns AbGroup, or None if the number of generating multisets exceeds `budget` (default 30000: C(m+n-1,n) with the dense
    remainder of the unit elimination is the limit of this pure-Python code, see the report)."""
    qs = tuple(qs)
    if prank(qs) > n:
        return AbGroup()  # no multiset of n characters generates H^vee
    key = (qs, n, tuple(sorted(auts)))
    if key in _CACHE:
        return _CACHE[key]
    m = math.prod(qs)
    if multiset_count(m, n) > 40 * budget:  # hopeless without even counting
        return None
    ch = chars_of(qs)
    add, neg, sub, gm, full = ch.add, ch.neg, ch.sub, ch.gen_mask, ch.full
    # budget is measured in GENERATING multisets (the actual number of unknowns before the dup-identification)
    cnt = 0
    for cb in itertools.combinations_with_replacement(range(m), n):
        mk = 0
        for c in cb:
            mk |= gm[c]
        if mk == full:
            cnt += 1
            if cnt > budget:
                return None
    vid = {}
    rows = []

    def var(S):
        v = vid.get(S)
        if v is None:
            v = vid[S] = len(vid)
        return v

    def red(lst):
        s = sorted(set(lst))
        if s and s[0] == 0:
            s = s[1:]
        return tuple(s)

    seen_v = set()
    for cb in itertools.combinations_with_replacement(range(m), n):
        mk = 0
        for c in cb:
            mk |= gm[c]
        if mk != full:
            continue
        S = red(cb)
        vS = var(S)
        # (V)
        if S not in seen_v:
            for i in range(n):
                ci = cb[i]
                if ci == 0:
                    continue
                ni = neg[ci]
                if any(cb[j] == ni for j in range(i + 1, n)):
                    seen_v.add(S)
                    rows.append({vS: 1})
                    break
        # (B)
        pairs = set()
        for i in range(n):
            ci = cb[i]
            if ci == 0:
                continue
            for j in range(i + 1, n):
                cj = cb[j]
                if cj == 0 or cj == ci or (ci, cj) in pairs:
                    continue
                pairs.add((ci, cj))
                d = sub[ci][cj]
                b1 = list(cb)
                b1[i] = d
                b2 = list(cb)
                b2[j] = neg[d]
                v1, v2 = var(red(b1)), var(red(b2))
                row = {vS: 1}
                row[v1] = row.get(v1, 0) - 1
                row[v2] = row.get(v2, 0) - 1
                rows.append(row)
    # (C): generators of the permutation group induced by A on H^vee
    perms = _perm_generators([tuple(ch.apply_aut(a)) for a in auts], m)
    inv_S = list(vid.items())
    for p in perms:
        for S, v in inv_S:
            S2 = tuple(sorted(p[c] for c in S))
            if S2 != S:
                rows.append({v: 1, vid[S2]: -1})
    free, d = coker_of_rows(len(vid), rows)
    res = AbGroup(free, primary(d))
    _CACHE[key] = res
    return res


def _perm_generators(perms, m):
    """small generating subset of the permutation group {perms} (tuples of length m), identity excluded"""
    ident = tuple(range(m))
    todo = {p for p in perms if p != ident}
    if not todo:
        return []
    target = len(todo | {ident})
    gens, cur = [], {ident}
    for p in sorted(todo):
        if p in cur:
            continue
        gens.append(p)
        # closure of <gens> as a set of permutations
        cur = {ident}
        stack = [ident]
        while stack:
            x = stack.pop()
            for g in gens:
                y = tuple(g[i] for i in x)
                if y not in cur:
                    cur.add(y)
                    stack.append(y)
        if len(cur) == target:
            break
    return gens


# ============================================================================================ BC_n(G)
class Result:
    def __init__(self, G, n, total, per_class, nclasses, seconds):
        self.G, self.n, self.total, self.per_class, self.nclasses, self.seconds = G, n, total, per_class, nclasses, seconds


class BC52:
    """BC_n(G) for many n, sharing the enumeration of the classes [H,Y]"""

    def __init__(self, G, verbose=False):
        self.G = G
        t0 = time.time()
        self.ctx = Ctx(G)
        self.ab = self.ctx.abelian_subgroups()  # all non-trivial abelian subgroups (dict mask -> Sub)
        self.classes = classes_HY(G, self.ctx, verbose, self.ab)
        self.t_classes = time.time() - t0

    def invariants(self):
        """(exponent l, max order a of an abelian subgroup, sorted orders of the maximal abelian subgroups)"""
        G = self.G
        l = G.exponent()
        subs = sorted(self.ab.values(), key=lambda S: -len(S.elems))
        if not subs:
            return l, 1, [1]
        maxl = []
        for i, H in enumerate(subs):
            if not any(K.mask != H.mask and K.mask & H.mask == H.mask for K in subs[:i]):
                maxl.append(len(H.elems))
        return l, len(subs[0].elems), sorted(maxl)

    def bc(self, n, budget=30000, limit=0):
        """BC_n(G); None if some B_n(H) is over `budget` generating multisets or over `limit` seconds each"""
        t0 = time.time()
        total = AbGroup()
        per = []
        for c in self.classes:
            g = with_limit(limit, bn_quotient, c.qs, n, c.auts, budget)
            if g is None:
                return None
            per.append((c, g))
            total = total + g
        return Result(self.G, n, total, per, len(self.classes), time.time() - t0)


def bc(G, n, budget=30000):
    return BC52(G).bc(n, budget)


def main():
    a = sys.argv[1:]
    if not a:
        print(__doc__)
        return
    G = make_group(a[0])
    ns = [int(x) for x in a[1:] if x.isdigit()] or [2]
    B = BC52(G)
    print(f"{G.name}: |G|={G.n}, {len(B.classes)} classes [H,Y] ({B.t_classes:.2f}s)")
    for n in ns:
        r = B.bc(n)
        if r is None:
            print(f"  BC_{n}: over budget")
            continue
        print(f"  BC_{n}({G.name}) = {r.total}   [{r.seconds:.2f}s]")
        if "--classes" in a:
            for c, g in r.per_class:
                if not g.is_zero():
                    print(f"      |H|={c.Hsize} |Y|={c.Ysize} H~{'x'.join(map(str, c.qs))} |A|={len(c.auts)}: {g}")


if __name__ == "__main__":
    main()
