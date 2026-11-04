import unittest, random
from scripts.modcert import bn as bnmod, cert_a
from scripts.modcert.modules import QuotientModule
from scripts.modcert import fplin


class TestCertA(unittest.TestCase):
    def roundtrip(self, p, r, n):
        bn = bnmod.BN(p, r, n)
        gens = bnmod.standard_generators(p, r)
        txt = cert_a.dumps(bn, cert_a.produce(bn, gens))
        facts = cert_a.check(txt)
        self.assertEqual(facts["group_order"], bnmod.gl_order(p, r))
        return txt

    def test_small(self):
        for pr in [(2, 2, 2), (2, 3, 3), (3, 2, 2), (5, 2, 2)]:
            self.roundtrip(*pr)

    def test_negative_corrupted_X_detected(self):
        txt = self.roundtrip(2, 2, 2)
        lines = txt.split("\n")
        i = next(k for k, ln in enumerate(lines) if ln.startswith("1 ") and k > 3)   # first row of some X
        a, b = lines[i].split()[1:3]
        lines[i] = "1 " + str((int(a) + 1) % 100) + " " + b
        bad = "\n".join(lines)
        self.assertNotEqual(bad, txt)
        with self.assertRaises(AssertionError):
            cert_a.check(bad)

    def test_negative_non_invariant_relation_set(self):
        """if one relation of the model is forgotten, the lattice is no longer GL-stable and the producer must fail."""
        class Broken(bnmod.BN):
            def relation_rows(self):
                rows = super().relation_rows()
                return rows[:-1] if self._rows is None or True else rows
        bn = Broken(3, 2, 2)
        bn._rows = None
        bn._rows = list(bnmod.BN.relation_rows(bn))[:-1]
        with self.assertRaises(RuntimeError):
            cert_a.produce(bn, bnmod.standard_generators(3, 2))

    def test_negative_non_generating(self):
        bn = bnmod.BN(3, 2, 2)
        gens = bnmod.standard_generators(3, 2)[:1]      # only a transvection: does not generate GL_2(F_3)
        txt = cert_a.dumps(bn, cert_a.produce(bn, gens))
        with self.assertRaises(AssertionError):
            cert_a.check(txt)

    def test_action_is_homomorphism_on_module(self):
        """rho_{gh} = rho_g rho_h for the column-convention matrices of M (x) F_l -- guards against the anti-homomorphism trap."""
        for (p, r, n, l) in [(2, 2, 2, 2), (3, 2, 2, 3), (3, 2, 2, 73), (2, 3, 3, 2)]:
            bn = bnmod.BN(p, r, n)
            Q = QuotientModule(bn, l)
            group = sorted(bnmod.gl_closure(bnmod.standard_generators(p, r), p, r))
            rnd = random.Random(1)
            for _ in range(60):
                g, h = rnd.choice(group), rnd.choice(group)
                gh = bnmod.mat_mul(g, h, p)
                self.assertEqual(Q.rho(gh), fplin.mat_mul(Q.rho(g), Q.rho(h), l))


if __name__ == "__main__":
    unittest.main()
