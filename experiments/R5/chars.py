#!/usr/bin/env python3
"""R5: dim of the chi-eigenspace (chi a character of F_p^*) of Hom(B_2(Z/p), C), computed over F_l with l = 1 mod (p-1) prime.
phi(a,b)=chi(a) f(b/a);  conditions: f(t)=chi(t) f(1/t);  f(-1)=0;  f(t)=chi(1-t) f(t/(1-t)) + f(t-1)  (t != 0,1)."""
import sys

def is_prime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True

def prim_root(p):
    for g in range(2, p):
        x, ok = 1, True
        seen = set()
        for _ in range(p - 1):
            x = x * g % p
            seen.add(x)
        if len(seen) == p - 1: return g
    return 1

def rank_mod(rows, ncols, l):
    rows = [r[:] for r in rows]
    rk = 0
    for c in range(ncols):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][c] % l:
                piv = i; break
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], -1, l)
        rows[rk] = [x * inv % l for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % l:
                f = rows[i][c]
                rows[i] = [(x - f * y) % l for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def dims(p):
    l = p - 1 + (p - 1) * 1
    k = 2
    while True:
        l = 1 + k * (p - 1)
        if is_prime(l) and l > 1000: break
        k += 1
    g = prim_root(p)
    dlog = {pow(g, e, p): e for e in range(p - 1)}
    # primitive (p-1)-th root of unity in F_l
    z = None
    for h in range(2, l):
        zz = pow(h, (l - 1) // (p - 1), l)
        if all(pow(zz, (p - 1) // q, l) != 1 for q in range(2, p) if (p - 1) % q == 0 and is_prime(q)):
            z = zz; break
    out = {}
    for j in range(p - 1):  # chi = chi_j: chi(g^e)=z^{j e}
        chi = lambda t: pow(z, j * dlog[t % p], l)
        idx = {t: i for i, t in enumerate(range(1, p))}
        rows = []
        for t in range(1, p):
            r = [0] * (p - 1)
            r[idx[t]] += 1
            r[idx[pow(t, -1, p)]] -= chi(t)
            rows.append([x % l for x in r])
        r = [0] * (p - 1); r[idx[p - 1]] = 1; rows.append(r)
        for t in range(2, p):
            r = [0] * (p - 1)
            r[idx[t]] += 1
            r[idx[t * pow(1 - t, -1, p) % p]] -= chi(1 - t)
            r[idx[(t - 1) % p]] -= 1
            rows.append([x % l for x in r])
        out[j] = (p - 1) - rank_mod(rows, p - 1, l)
    return out

for p in [int(a) for a in sys.argv[1:]]:
    d = dims(p)
    ev = {j: v for j, v in d.items() if j % 2 == 0}
    od = {j: v for j, v in d.items() if j % 2 == 1}
    print("p=%d  total=%d  odd chars: dims %s (sum %d) | even chars: dims %s (sum %d)" % (
        p, sum(d.values()), sorted(set(od.values())), sum(od.values()), dict((j, v) for j, v in ev.items() if v), sum(ev.values())))
