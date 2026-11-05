import random
import unittest
from fractions import Fraction

from scripts.modcert import bn as bnmod, cert_b, cert_st, chars, steinberg


def build_b(p, r, n, l, seed=1):
    return cert_b.build(p, r, n, l, bnmod.standard_generators(p, r), random.Random(seed))


class TestCertB(unittest.TestCase):
    def test_positive(self):
        for (p, r, n, l, dims_sorted) in [(2, 2, 2, 2, [2]), (2, 3, 3, 2, [8]), (3, 2, 2, 73, [3, 4]), (3, 2, 2, 3, [2, 2, 3])]:
            f = cert_b.check(cert_b.dumps(build_b(p, r, n, l)))
            self.assertEqual(sorted(f["factor_dims"]), dims_sorted)

    def test_dimension_sum(self):
        f = cert_b.check(cert_b.dumps(build_b(5, 2, 2, 241)))
        self.assertEqual(sum(f["factor_dims"]), 46)
        f = cert_b.check(cert_b.dumps(build_b(5, 2, 2, 5)))
        self.assertEqual(sum(f["factor_dims"]), 48)      # 46 free + (Z/5)^2 torsion

    def test_negative_T_corrupted(self):
        txt = cert_b.dumps(build_b(3, 2, 2, 73))
        lines = txt.split("\n")
        i = lines.index("T") + 1
        row = lines[i].split()
        row[0] = str((int(row[0]) + 1) % 73)
        lines[i] = " ".join(row)
        with self.assertRaises((AssertionError, ValueError)):
            cert_b.check("\n".join(lines))

    def test_negative_bad_block_sizes(self):
        """claiming a 7-dim module is a chain 1+6 (not invariant) must fail"""
        c = build_b(3, 2, 2, 73)
        c["sizes"] = [1, 6]
        c["certs"] = [None, None]
        txt = cert_b.dumps(dict(c, certs=[([("one",)], [1] * 6, [1] * 6)] * 2))
        with self.assertRaises(AssertionError):
            cert_b.check(txt)

    def test_negative_norton_vector_corrupted(self):
        txt = cert_b.dumps(build_b(2, 3, 3, 2))
        lines = txt.split("\n")
        i = next(k for k, ln in enumerate(lines) if ln.startswith("v "))
        parts = lines[i].split()
        parts[1] = str(1 - int(parts[1]))
        lines[i] = " ".join(parts)
        with self.assertRaises(AssertionError):
            cert_b.check("\n".join(lines))

    def test_negative_reducible_module_has_no_norton_certificate(self):
        """take the module mod l=3 (factors 3,2,2) and pretend it is one irreducible block: Norton must fail"""
        c = build_b(3, 2, 2, 3)
        c["sizes"] = [7]
        # give any program/vectors: the block-triangularity is vacuous, so only Norton can reject
        txt = cert_b.dumps(dict(c, certs=[([("one",)], [1] + [0] * 6, [1] + [0] * 6)]))
        with self.assertRaises(AssertionError):
            cert_b.check(txt)


class TestSteinberg(unittest.TestCase):
    def test_flag_counts(self):
        self.assertEqual([len(steinberg.all_flags(2, r)) for r in (2, 3, 4)], [3, 21, 315])

    def test_positive(self):
        for r in (2, 3, 4):
            gens = bnmod.standard_generators(2, r)
            c = cert_st.build(2, r, r, 2, gens, random.Random(5))
            f = cert_st.check(cert_st.dumps(c))
            self.assertEqual(f["dim"], 2 ** (r * (r - 1) // 2))

    def test_negative_phi_corrupted(self):
        gens = bnmod.standard_generators(2, 3)
        c = cert_st.build(2, 3, 3, 2, gens, random.Random(5))
        c["Phi"][0][0] ^= 1
        with self.assertRaises((AssertionError, ValueError)):
            cert_st.check(cert_st.dumps(c))

    def test_negative_u_not_regular(self):
        gens = bnmod.standard_generators(2, 3)
        c = cert_st.build(2, 3, 3, 2, gens, random.Random(5))
        c["u"] = [0] * 8
        with self.assertRaises(AssertionError):
            cert_st.check(cert_st.dumps(c))

    def test_twisted_steinberg_p3(self):
        """B_3(F_3^2) (x) F_3 is St (x) det (explicit intertwiner), and NOT St: the wrong twist must be rejected."""
        gens = bnmod.standard_generators(3, 2)
        c = cert_st.build(3, 2, 3, 3, gens, random.Random(1), twist=1)
        f = cert_st.check(cert_st.dumps(c))
        self.assertEqual((f["twist"], f["dim"]), (1, 3))
        bad = cert_st.dumps(c).replace("certSt 3 2 3 3 1", "certSt 3 2 3 3 0")
        with self.assertRaises(AssertionError):
            cert_st.check(bad)

    def test_odd_p_module_is_not_steinberg(self):
        """p = 3, r = n = 2: M (x) F_3 has dimension 7 != 3 = p^1, so it cannot be St; the checker must refuse."""
        gens = bnmod.standard_generators(3, 2)
        txt = "certSt 3 2 2 3\\ngens %d\\n" % len(gens)
        txt = txt.replace("\\n", "\n")
        for g in gens:
            txt += "gen " + " ".join(str(x) for row in g for x in row) + "\n"
        txt += "dim 3\nPhi\n1 0 0\n0 1 0\n0 0 1\nu 1 0 0\n"
        with self.assertRaises(AssertionError):
            cert_st.check(txt)


class TestChars(unittest.TestCase):
    def test_p3(self):
        res, D = chars.verify(3, chars.legendre_sign)
        self.assertEqual(res["<psi1,psi1>"], 1)
        self.assertEqual(res["<psi2,psi2>"], 1)
        self.assertEqual(res["<psi1,psi2>"], 0)
        self.assertEqual((res["deg psi1"], res["deg psi2"], res["dim M(x)Q"]), (3, 4, 7))
        self.assertTrue(res["chi_M == psi1+psi2 on all of G"])
        self.assertEqual(res["<chi_M,chi_M>"], 2)
        self.assertEqual(len(res["classes"]), 8)                  # GL_2(F_3) has 8 conjugacy classes
        self.assertEqual(sum(c[0] for c in res["classes"]), 48)

    def test_wrong_twist_is_rejected(self):
        res, _ = chars.verify(3, lambda a, q: 1)
        self.assertFalse(res["chi_M == psi1+psi2 on all of G"])


if __name__ == "__main__":
    unittest.main()
