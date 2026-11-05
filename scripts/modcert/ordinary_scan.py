"""R8 item 3: ordinary decomposition of B_2(F_p^2) (x) C for odd primes p, from EXACT character values (brauer.py), compared with
the R5 prediction  mult(St (x) nu) = g(X_0(p)) + [nu odd]  and with the R5 table (experiments/R5/glmult_scan.out).

usage: python3 -m scripts.modcert.ordinary_scan 3 5 7 11 13        (one line per prime; ~ seconds up to p = 11)
Free rank and torsion exponent of B_2(F_p^2) are the R5/R6 closed formulas ONLY to choose a prime l > 2*rank with l not dividing the
torsion order; the dimension is then MEASURED (Q.d must equal the rank, else the run is rejected).
"""
import sys
import time
from collections import Counter
from math import gcd

from . import brauer


def isprime(n):
    return n > 1 and all(n % k for k in range(2, int(n ** 0.5) + 1))


def genus_x0(p):
    """g(X_0(p)) for a prime p >= 5 (standard formula, READ from memory; p = 3 -> 0)."""
    return (p + 1) // 12 - (1 if p % 12 == 1 else 0) if p >= 5 else 0


def pick_l(p):
    rank = (p - 1) * (p ** 3 + 6 * p * p - p + 6) // 24
    tors = p * (p * p - 1) // 24 if p >= 5 else 1
    return rank, next(n for n in range(2 * rank + 1, 10 ** 7) if isprime(n) and gcd(n, 2 * tors * p) == 1)


def run(p):
    rank, l = pick_l(p)
    t = time.time()
    dec = brauer.decompose(p, l)
    assert dec["dim"] == rank, (dec["dim"], rank)
    assert dec["dim_check"][0] == dec["dim_check"][1] and dec["norm_check"][0] == dec["norm_check"][1]
    st, ps, cu, lin = brauer.summarize(dec)
    even = sum(m for k, m in st.items() if int(k.split("^")[1]) % 2 == 0)
    odd = sum(m for k, m in st.items() if int(k.split("^")[1]) % 2 == 1)
    half = (p - 1) // 2
    g0 = genus_x0(p)
    ok = all(m == g0 + (int(k.split("^")[1]) % 2) for k, m in st.items())
    hist = Counter(m for _, m in ps)
    npsdistinct = len(ps)
    ctot = sum(m for _, m in cu)
    return (f"p={p:<3} l={l:<8} dim={dec['dim']:<6} <chi,chi>={dec['norm_check'][1]:<5} | St even total {even:<4} odd total {odd:<4} "
            f"(per char: g(X0)={g0} + [odd]: {'OK' if ok else 'FAIL'}) | PS distinct {npsdistinct:<4} hist {dict(sorted(hist.items()))} | "
            f"cusp total {ctot} | dim-check, norm-check passed | {time.time() - t:.1f}s")


if __name__ == "__main__":
    for p in map(int, sys.argv[1:]):
        print(run(p), flush=True)
