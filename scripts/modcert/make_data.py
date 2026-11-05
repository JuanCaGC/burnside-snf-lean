"""UNTRUSTED producer driver: writes the certificates in data/modcert/.   usage: python3 -m scripts.modcert.make_data"""
import os
import random
import time

from . import bn as bnmod, cert_a, cert_b, cert_st

OUT = os.path.join(os.path.dirname(__file__), "..", "..", "data", "modcert")

CASES_A = [(2, 2, 2), (2, 3, 3), (2, 4, 4), (3, 2, 2), (3, 2, 3), (5, 2, 2), (7, 2, 2)]
CASES_B = [(2, 2, 2, 2), (2, 3, 3, 2), (2, 4, 4, 2), (3, 2, 2, 3), (3, 2, 2, 73), (3, 2, 3, 3), (5, 2, 2, 5), (5, 2, 2, 241)]
CASES_ST = [(2, 2, 2, 2, 0), (2, 3, 3, 2, 0), (2, 4, 4, 2, 0), (3, 2, 3, 3, 1), (3, 3, 4, 3, 1)]   # last entry: det-twist exponent


def main():
    os.makedirs(OUT, exist_ok=True)
    for (p, r, n) in CASES_A:
        t = time.time()
        bn = bnmod.BN(p, r, n)
        txt = cert_a.dumps(bn, cert_a.produce(bn, bnmod.standard_generators(p, r)))
        open(os.path.join(OUT, f"certA_p{p}_r{r}_n{n}.txt"), "w").write(txt)
        print("A", (p, r, n), f"{time.time() - t:.1f}s", flush=True)
    for (p, r, n, l) in CASES_B:
        t = time.time()
        c = cert_b.build(p, r, n, l, bnmod.standard_generators(p, r), random.Random(20261104))
        open(os.path.join(OUT, f"certB_p{p}_r{r}_n{n}_l{l}.txt"), "w").write(cert_b.dumps(c))
        print("B", (p, r, n, l), c["sizes"], f"{time.time() - t:.1f}s", flush=True)
    for (p, r, n, l, tw) in CASES_ST:
        t = time.time()
        c = cert_st.build(p, r, n, l, bnmod.standard_generators(p, r), random.Random(20261104), twist=tw)
        open(os.path.join(OUT, f"certSt_p{p}_r{r}_n{n}_l{l}.txt"), "w").write(cert_st.dumps(c))
        print("St", (p, r, n, l), f"{time.time() - t:.1f}s", flush=True)


if __name__ == "__main__":
    main()
