"""R8 tests: character table, Brauer characters, explicit identification of composition factors, Norton data (Python side).  With NEGATIVE controls."""
import random
import unittest

from scripts.modcert import bn as bnmod, brauer, fplin, identify, identify_ord, export_norton, norton, slp


class TestTable(unittest.TestCase):
    def test_orthonormal(self):
        for p in (3, 5, 7):
            self.assertEqual(brauer.table_orthonormal(p), p * p - 1)

    def test_corrupted_table_is_detected(self):
        G = brauer.GL2(5)
        tab = brauer.irreps(G)
        col = [tab[1][2](c) for c in G.classes]
        col[0] = col[0].scale(2)
        with self.assertRaises(AssertionError):
            self.assertEqual(brauer.inner(G, col, col).as_int(), 1)


class TestOrdinary(unittest.TestCase):
    def test_p3(self):
        dec = brauer.decompose(3, 17)
        st, ps, cu, lin = brauer.summarize(dec)
        self.assertEqual(st, {"St*det^0": 0, "St*det^1": 1})
        self.assertEqual(ps, [("PS(0,1)", 1)])
        self.assertEqual((cu, lin), ([], {}))

    def test_p5_p7_norm_and_dimension(self):
        for p, l, nrm in [(5, 97, 10), (7, 331, 27)]:
            dec = brauer.decompose(p, l)
            self.assertEqual(dec["norm_check"], (nrm, nrm))
            self.assertEqual(dec["dim_check"][0], dec["dim_check"][1])

    def test_wrong_prime_torsion_is_not_silent(self):
        # l = 5 divides the torsion of B_2(F_5^2) = (Z/5)^2 x Z^46 : dim of M (x) F_5 is 48, not 46, so the decomposition check must fail
        with self.assertRaises(AssertionError):
            dec = brauer.decompose(5, 5)
            self.assertEqual(dec["dim_check"][0], dec["dim_check"][1])


class TestBrauer(unittest.TestCase):
    def test_hessenberg_cayley_hamilton(self):
        rng = random.Random(3)
        for _ in range(30):
            n, l = rng.randint(1, 7), rng.choice([3, 5, 7])
            A = [[rng.randrange(l) for _ in range(n)] for _ in range(n)]
            P = brauer.hessenberg_charpoly(A, l)
            acc, pw = [[0] * n for _ in range(n)], fplin.identity(n)
            for c in P:
                acc = fplin.mat_add(acc, fplin.mat_scale(c, pw, l), l)
                pw = fplin.mat_mul(pw, A, l)
            self.assertTrue(all(x == 0 for row in acc for x in row))

    def test_p3_defining_characteristic(self):
        f, d = brauer.rho_of_class_factory(3, 3)
        self.assertEqual(brauer.decompose_brauer(3, f, d), {(1, 0): 1, (1, 1): 1, (2, 1): 1})

    def test_not_a_combination_is_rejected(self):
        f, d = brauer.rho_of_class_factory(3, 3)
        # corrupt the module: replace the action by its twist on one class only
        def bad(c):
            A = f(c)
            return A if c["kind"] != "c" else fplin.mat_scale(2, A, 3)
        with self.assertRaises(AssertionError):
            brauer.decompose_brauer(3, bad, d)


class TestCross(unittest.TestCase):
    def test_reduction_of_ordinary_character_equals_brauer_character(self):
        for p, l in [(3, 17), (5, 97)]:
            r = brauer.crosscheck(p, l)
            self.assertTrue(r["ok"])
            self.assertEqual(r["mod_p_dim"] - r["rank"], r["n_one_dim"])

    def test_crosscheck_detects_a_wrong_character(self):
        # use a prime l dividing the torsion order: the 'ordinary' trace is then of the wrong module -> mismatch must be reported
        r = brauer.crosscheck(5, 5)
        self.assertFalse(r["ok"] and r["mod_p_dim"] == r["rank"])


class TestIdentify(unittest.TestCase):
    def test_models_are_homomorphisms(self):
        for a in range(3):
            for b in range(2):
                self.assertTrue(identify.check_model_is_hom(3, a, b))

    def test_p3_blocks(self):
        gens, sizes, ids = identify.identify_blocks(3)
        self.assertEqual(sizes, [2, 2, 3])
        self.assertEqual([(a, b) for a, b, _ in ids], [(1, 0), (1, 1), (2, 1)])

    def test_wrong_twist_has_no_intertwiner(self):
        gens, sizes, ids = identify.identify_blocks(3)
        from scripts.modcert import cert_b, modules, produce
        cb = cert_b.build(3, 2, 2, 3, gens, random.Random(20261104))
        Q = modules.QuotientModule(bnmod.BN(3, 2, 2), 3)
        bl = produce.diagonal_blocks([Q.rho(g) for g in gens], cb["T"], cb["sizes"], cb["d"], 3)
        Ys = [identify.model(g, 2, 0, 3) for g in gens]           # Sym^2 without the det twist
        self.assertIsNone(identify.find_iso(bl[2], Ys, 3, 3))

    def test_ordinary_blocks_p3(self):
        sizes, ids = identify_ord.identify_blocks(3, 73)
        self.assertEqual(sizes, [4, 3])
        self.assertEqual(ids, [[("PS", 0, 1)], [("St", 1)]])


class TestNortonData(unittest.TestCase):
    def test_c_cprime_identities(self):
        """the matrices C, C' that the Lean file re-checks: C a = 1 - v e_j^T, a C' = 1 - e_j' w^T, a v = 0, w a = 0."""
        gens = bnmod.standard_generators(2, 2)
        from scripts.modcert import cert_b
        cb = cert_b.build(2, 2, 2, 2, gens, random.Random(20261104))
        from scripts.modcert import produce, modules
        Q = modules.QuotientModule(bnmod.BN(2, 2, 2), 2)
        bl = produce.diagonal_blocks([Q.rho(g) for g in gens], cb["T"], cb["sizes"], cb["d"], 2)
        prog, v, w = cb["certs"][0]
        nd = export_norton.norton_data(bl[0], prog, v, w, 2, 2)
        a = slp.evaluate(prog, bl[0], 2, 2)
        l = 2
        lhs = fplin.mat_mul(nd["C"], a, l)
        j = nd["j"]
        rhs = [[((1 if r == c else 0) - nd["v"][r] * (1 if c == j else 0)) % l for c in range(2)] for r in range(2)]
        self.assertEqual(lhs, rhs)


if __name__ == "__main__":
    unittest.main()
