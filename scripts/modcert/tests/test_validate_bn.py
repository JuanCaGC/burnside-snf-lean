"""Validation of bn.py against the values recorded in vendor/groups/bc/REPORT.md (Julia, commit 055d1b5).
Run:  python3 -m unittest scripts.modcert.tests.test_validate_bn -v     (from the repository root)"""
import unittest
from collections import Counter

from scripts.modcert.bn import BN
from scripts.modcert.intlin import cokernel


def primary(tors):
    """invariant factors -> prime-power elementary divisors (Z/14 = Z/2 x Z/7)"""
    out = Counter()
    for t in tors:
        q, d = t, 2
        while q > 1:
            if q % d == 0:
                pe = 1
                while q % d == 0:
                    q //= d
                    pe *= d
                out[pe] += 1
            d += 1
    return out


def invariants(p, r, n):
    bn = BN(p, r, n)
    free, tors = cokernel(bn.relation_rows(), bn.N)
    return bn, free, primary(tors)


class TestJuliaReport(unittest.TestCase):
    def test_p2_r2_n2(self):          # REPORT: B_2(F_2^2) = (Z/2)^2
        bn, free, tors = invariants(2, 2, 2)
        self.assertEqual((free, dict(tors)), (0, {2: 2}))

    def test_p3_r2_n2(self):          # REPORT: Z^7, no torsion
        bn, free, tors = invariants(3, 2, 2)
        self.assertEqual((free, dict(tors)), (7, {}))

    def test_p5_r2_n2(self):          # REPORT: (Z/5)^2 x Z^46
        bn, free, tors = invariants(5, 2, 2)
        self.assertEqual((free, dict(tors)), (46, {5: 2}))

    def test_p7_r2_n2(self):          # REPORT: (Z/2)^3 x (Z/7)^3 x Z^159
        bn, free, tors = invariants(7, 2, 2)
        self.assertEqual((free, dict(tors)), (159, {2: 3, 7: 3}))

    def test_p11_p13_r2_n2(self):     # REPORT table: p=11: (Z/5)^5 x (Z/11)^5 x Z^855 ; p=13: (Z/7)^6 x (Z/13)^6 x Z^1602
        _, free, tors = invariants(11, 2, 2)
        self.assertEqual((free, dict(tors)), (855, {5: 5, 11: 5}))
        _, free, tors = invariants(13, 2, 2)
        self.assertEqual((free, dict(tors)), (1602, {7: 6, 13: 6}))

    def test_p2_r3_n3(self):          # REPORT: N = 28 generators, (Z/2)^8
        bn, free, tors = invariants(2, 3, 3)
        self.assertEqual(bn.N, 28)
        self.assertEqual((free, dict(tors)), (0, {2: 8}))

    def test_p2_r4_n4_counts(self):   # REPORT: N = 840 generators (relation rank 776 over F_2 is checked in test_f2_rank)
        self.assertEqual(BN(2, 4, 4).N, 840)

    def test_B_n_vanishes_below_r(self):   # paper section 6.1:  B_n(F_p^r) = 0 for n < r (no generating symbol exists)
        self.assertEqual(BN(2, 3, 2).N, 0)
        self.assertEqual(BN(3, 3, 2).N, 0)


if __name__ == "__main__":
    unittest.main()


def gauss_binomial(r, m, p):
    num = den = 1
    for i in range(m):
        num *= p ** (r - i) - 1
        den *= p ** (i + 1) - 1
    return num // den


def bc_free_rank(p, r, n):
    """free rank of BC_n(F_p^r) via (6.1): sum over pairs H'' <= H' <= G of B_n(H'') ; #pairs with dim H''=m, dim H'=k
    is  [r choose k]_p [k choose m]_p .  Only the free rank (torsion is not tracked here)."""
    tot = 0
    for m in range(1, r + 1):
        bn = BN(p, m, n)
        free, _ = cokernel(bn.relation_rows(), bn.N)
        pairs = sum(gauss_binomial(r, k, p) * gauss_binomial(k, m, p) for k in range(m, r + 1))
        tot += pairs * free
    return tot


class TestFormula61AgainstJulia(unittest.TestCase):
    """REPORT.md (section Problem 6.1, 'Raw data'): BC_2(F_3^2) = Z^15, BC_3(F_3^2) = Z^3, BC_3(F_3^3) = Z^144,
    BC_2(F_5^2) = (Z/5)^2 x Z^70.  We rebuild them from OUR B_n(F_p^m) and formula (6.1)."""

    def test_bc2_f3_2(self):
        self.assertEqual(bc_free_rank(3, 2, 2), 15)

    def test_bc3_f3_2(self):
        self.assertEqual(bc_free_rank(3, 2, 3), 3)

    def test_bc3_f3_3(self):
        self.assertEqual(bc_free_rank(3, 3, 3), 144)

    def test_bc2_f5_2(self):
        self.assertEqual(bc_free_rank(5, 2, 2), 70)
