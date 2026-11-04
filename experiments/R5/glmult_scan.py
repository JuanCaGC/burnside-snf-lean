import sys
sys.argv = ['x']
exec(open('glmult.py').read().split('if __name__')[0])
import collections
def isprime(n): return n > 1 and all(n % q for q in range(2, int(n ** .5) + 1))
for p in [q for q in range(3, 62) if isprime(q)]:
    res = run(p, dimV_formula(p), verbose=False)
    # per-character multiplicities of St (x) omega^k
    # recompute St per k quickly from the run's internals is not exposed; rerun minimal
    print("p=%2d mod12=%2d | St even total %3d odd total %3d (chars: %d even, %d odd) | PS distinct %4d hist %s | cusp total %s" % (
        p, p % 12, res["St_even"], res["St_odd"], (p - 1) // 2, (p - 1) // 2, res["PS_distinct"], {int(k): v for k, v in res["PS_mult_hist"].items()}, res.get("cusp_total")), flush=True)
