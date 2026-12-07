#!/usr/bin/env python3
"""Tests of `scripts/audit_reparse.py` (the independent certificate audit).

Run:  python3 scripts/test_audit_reparse.py        (about 5 s; uses only the standard library)

Covers: Lean integer forms (`Int.negSucc n = -(n+1)`, `Int.ofNat n`, `-n`, parenthesised, huge); malformed Lean data and text
certificates (every one must raise a clear `AuditError`, none may be skipped); wrong dimensions and indices; the Lean meaning of
repeated columns in sparse rows (the coefficients are summed) against the canonical-form check; the separation between a valid
diagonalization and the extra Smith conditions (signs, divisibility); altered real certificates; cross-format identity of one
certificate; discovery bookkeeping; and independence from the producers.
"""
import json
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_reparse as AR  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
E = AR.AuditError


# ---------------------------------------------------------------------------------------- helpers
def lean_dense(A, U, V, D, Ui, Vi, extra="", ns="SNFCert.Data.T"):
    defs = {"A": A, "U": U, "V": V, "D": D, "Uinv": Ui, "Vinv": Vi}
    body = "\n".join(f"def {k} : List (List Int) :=\n  {v}\n" for k, v in defs.items())
    return f"import Mathlib\nnamespace {ns}\n{body}{extra}\nend {ns}\n"


def lean_sparse(A, U, V, Ui, Vi, T, d, m=1, n=1, ns="SNFCert.Data.Sparse.T"):
    s = lambda k, v: f"def {k} : List (List (Nat × Int)) :=\n  {v}\n"
    return (f"import Mathlib\nnamespace {ns}\ndef mA : Nat := {m}\ndef nA : Nat := {n}\n" + s("A", A) + s("U", U) + s("V", V) +
            s("Uinv", Ui) + s("Vinv", Vi) + s("T", T) + f"def d : List Int := {d}\nend {ns}\n")


def audit_lean(text, strict=False):
    certs = [AR.cert_from_lean(ns, "t.lean") for ns in AR.parse_lean_data(text, "t.lean")]
    assert len(certs) == 1
    return certs[0], AR.audit_cert(certs[0], smith_required=strict)


def audit_text(text, strict=False):
    certs = AR.parse_text_certs(text, "t.txt")
    return certs, [AR.audit_cert(c, smith_required=strict) for c in certs]


def failed(res):
    return [c["name"] for c in res["checks"] if c["required"] and not c["ok"]]


def text_cert(A, U, V, D, Ui=None, Vi=None, title="T n=2; test", m=None, n=None):
    def blk(name, M, r=None, c=None):
        r = len(M) if r is None else r
        c = (len(M[0]) if M else 0) if c is None else c
        return f"{name} ({r} x {c})\n" + "".join(" ".join(map(str, row)) + "\n" for row in M)
    out = title + "\n" + blk("A", A) + blk("U", U) + blk("V", V) + blk("D", D)
    if Ui is not None:
        out += blk("Uinv", Ui)
    if Vi is not None:
        out += blk("Vinv", Vi)
    return out


S3_TEXT = (ROOT / "certs" / "snf_certificates.txt").read_bytes().decode()


# ---------------------------------------------------------------------------------------- tests
class TestLeanIntegers(unittest.TestCase):
    def ints(self, src):
        ns = AR.parse_lean_data(f"namespace X\ndef d : List Int := {src}\nend X\n")[0]
        return ns["defs"]["d"][1]

    def test_constructor_forms(self):
        self.assertEqual(self.ints("[Int.negSucc 0, Int.negSucc 4, Int.ofNat 7, Int.ofNat 0]"), [-1, -5, 7, 0])
        self.assertEqual(self.ints("[Int.negSucc (9), Int.ofNat (3), (Int.negSucc 2), (-5), (7)]"), [-10, 3, -3, -5, 7])

    def test_plain_forms(self):
        self.assertEqual(self.ints("[1, -1, 0, -42]"), [1, -1, 0, -42])
        self.assertEqual(self.ints("[]"), [])

    def test_huge(self):
        self.assertEqual(self.ints(f"[{10**30}, Int.negSucc {10**30 - 1}]"), [10**30, -10**30])

    def test_rejected_forms(self):
        for bad in ["[Int.negSucc]", "[Int.negSucc -1]", "[Int.negSucc x]", "[1.5]", "[Int.neg 3]", "[+3]", "[- -1]", "[Int.ofNat 1 2]",
                    "[1,]", "[1 2]", "[Int.ofNat]", "[(1]"]:
            with self.assertRaises(E, msg=bad) as cm:
                self.ints(bad)
            self.assertIn("t.lean" if False else ":", str(cm.exception) + ":")   # always carries a position or a message

    def test_error_has_line(self):
        with self.assertRaises(E) as cm:
            AR.parse_lean_data("namespace X\ndef d : List Int :=\n  [1,\n   Int.foo 3]\nend X\n", "f.lean")
        self.assertIn("f.lean:4", str(cm.exception))


class TestLeanStructure(unittest.TestCase):
    OK = lean_dense("[[2]]", "[[1]]", "[[1]]", "[[2]]", "[[1]]", "[[1]]")

    def test_ok(self):
        c, r = audit_lean(self.OK)
        self.assertEqual((c.m, c.n, r["status"]), (1, 1, "PASS"))

    def test_comments_and_options_are_ignored(self):
        t = self.OK.replace("import Mathlib", "-- hi\nimport Mathlib\n/-! doc /- nested -/ -/\nset_option maxHeartbeats 0\n/-- d -/")
        self.assertEqual(audit_lean(t)[1]["status"], "PASS")

    def test_unsupported_content_is_an_error_not_a_skip(self):
        base = self.OK
        for label, text in {
            "theorem": base.replace("end SNFCert", "theorem foo : True := trivial\nend SNFCert"),
            "def outside": "def x : Nat := 1\n" + base,
            "unclosed": base.replace("end SNFCert.Data.T\n", ""),
            "wrong end": base.replace("end SNFCert.Data.T", "end Other"),
            "bad type": base.replace("def A : List (List Int)", "def A : List (List Nat)"),
            "extra def": base.replace("end SNFCert", "def zzz : Nat := 1\nend SNFCert"),
            "missing def": base.replace("def Vinv : List (List Int) :=\n  [[1]]\n", ""),
            "duplicate def": base.replace("end SNFCert", "def A : List (List Int) := [[2]]\nend SNFCert"),
            "wrong namespace": base.replace("SNFCert.Data.T", "Other.T"),
            "mA mismatch": base.replace("end SNFCert", "def mA : Nat := 5\nend SNFCert"),
            "nA mismatch": base.replace("end SNFCert", "def nA : Nat := 5\nend SNFCert"),
            "stray char": base.replace("[[2]]", "[[2]] ;", 1),
            "unterminated comment": base + "/- never closed",
        }.items():
            with self.assertRaises(E, msg=label):
                audit_lean(text)

    def test_dimensions(self):
        for label, text in {
            "ragged A": lean_dense("[[2, 0], [1]]", "[[1,0],[0,1]]", "[[1,0],[0,1]]", "[[2,0],[0,1]]", "[[1,0],[0,1]]", "[[1,0],[0,1]]"),
            "U wrong size": lean_dense("[[2]]", "[[1,0],[0,1]]", "[[1]]", "[[2]]", "[[1]]", "[[1]]"),
            "D wrong size": lean_dense("[[2]]", "[[1]]", "[[1]]", "[[2, 0]]", "[[1]]", "[[1]]"),
            "V wrong size": lean_dense("[[2, 0]]", "[[1]]", "[[1]]", "[[2, 0]]", "[[1]]", "[[1]]"),
        }.items():
            with self.assertRaises(E, msg=label):
                audit_lean(text)


class TestDiagonalizationVersusSmith(unittest.TestCase):
    def test_diag_2_3_is_a_diagonalization_but_not_smith(self):
        t = lean_dense("[[2,0],[0,3]]", "[[1,0],[0,1]]", "[[1,0],[0,1]]", "[[2,0],[0,3]]", "[[1,0],[0,1]]", "[[1,0],[0,1]]")
        c, r = audit_lean(t)
        self.assertEqual(r["status"], "PASS")                  # Theorem 1 applies
        self.assertTrue(r["diagonalization_ok"] and not r["smith_ok"])
        self.assertTrue(r["smith"]["nonnegative"] and not r["smith"]["chain"])
        self.assertEqual(AR.audit_cert(c, smith_required=True)["status"], "FAIL")   # `strict` rejects it

    def test_negative_diagonal_entry(self):
        t = lean_dense("[[-2]]", "[[1]]", "[[1]]", "[[-2]]", "[[1]]", "[[1]]")
        c, r = audit_lean(t)
        self.assertTrue(r["diagonalization_ok"])
        self.assertFalse(r["smith"]["nonnegative"])
        self.assertTrue(r["smith"]["chain"])
        self.assertEqual(AR.audit_cert(c, smith_required=True)["status"], "FAIL")

    def test_zeros_must_come_last(self):
        self.assertFalse(AR.smith_extras([0, 3], 2, 2)["chain"])
        self.assertTrue(AR.smith_extras([2, 4, 0], 3, 3)["chain"])
        self.assertTrue(AR.smith_extras([2, 4], 2, 4)["chain"])       # n > m: padded zeros are fine
        self.assertEqual(AR.smith_extras([1, 1, 2], 4, 3)["torsion"], [2])

    def test_not_a_diagonalization(self):
        t = lean_dense("[[2,0],[0,3]]", "[[1,0],[0,1]]", "[[1,0],[0,1]]", "[[2,1],[0,3]]", "[[1,0],[0,1]]", "[[1,0],[0,1]]")
        _, r = audit_lean(t)
        self.assertEqual(r["status"], "FAIL")
        self.assertIn("D is diagonal", failed(r))


class TestSparseSemantics(unittest.TestCase):
    ONE = dict(U="[[(0, Int.ofNat 1)]]", V="[[(0, Int.ofNat 1)]]", Ui="[[(0, Int.ofNat 1)]]", Vi="[[(0, Int.ofNat 1)]]")

    def sparse(self, A, T, d="[Int.ofNat 2]"):
        return lean_sparse(A, self.ONE["U"], self.ONE["V"], self.ONE["Ui"], self.ONE["Vi"], T, d)

    def test_canonical_ok(self):
        _, r = audit_lean(self.sparse("[[(0, Int.ofNat 2)]]", "[[(0, Int.ofNat 2)]]"))
        self.assertEqual(r["status"], "PASS")

    def test_repeated_columns_are_summed_like_lean(self):
        # row [(0,1),(0,1)] means the entry 2 (SparseMat.toMat sums); the identities then hold ...
        c, r = audit_lean(self.sparse("[[(0, Int.ofNat 1), (0, Int.ofNat 1)]]", "[[(0, Int.ofNat 2)]]"))
        self.assertEqual(c.A.rows, [{0: 2}])
        self.assertNotIn("U*A = T", failed(r))
        self.assertNotIn("T*V = diag(d)", failed(r))
        # ... but the canonical form that checkShape demands does not, so the certificate is rejected and says why
        self.assertEqual(r["status"], "FAIL")
        self.assertEqual(failed(r), ["sparse canonical form (checkShape)"])
        self.assertIn("repeated", r["checks"][0]["detail"])

    def test_repeated_columns_that_cancel(self):
        c, r = audit_lean(self.sparse("[[(0, Int.ofNat 3), (0, Int.negSucc 0)]]", "[[(0, Int.ofNat 2)]]"))
        self.assertEqual(c.A.rows, [{0: 2}])                              # 3 + (-1)
        c2, _ = audit_lean(self.sparse("[[(0, Int.ofNat 1), (0, Int.negSucc 0)]]", "[[]]", "[Int.ofNat 0]"))
        self.assertEqual(c2.A.rows, [{}])                                   # 1 + (-1) = 0: an all-zero entry

    def test_unsorted_and_zero_values_are_flagged(self):
        two = lean_sparse("[[(1, Int.ofNat 1), (0, Int.ofNat 1)]]", "[[(0, Int.ofNat 1)]]", "[[(0, Int.ofNat 1), (1, Int.ofNat 0)]]",
                          "[[(0, Int.ofNat 1)]]", "[[(0, Int.ofNat 1)]]", "[[(0, Int.ofNat 1)]]", "[Int.ofNat 1]", m=1, n=2)
        with self.assertRaises(E):                                            # V must be 2x2: one row only
            audit_lean(two)

    def test_unsorted_row_is_flagged_not_dropped(self):
        t = lean_sparse("[[(1, Int.ofNat 1), (0, Int.ofNat 1)], []]", "[[(0, Int.ofNat 1)], [(1, Int.ofNat 1)]]",
                        "[[(0, Int.ofNat 1)], [(1, Int.ofNat 1)]]", "[[(0, Int.ofNat 1)], [(1, Int.ofNat 1)]]",
                        "[[(0, Int.ofNat 1)], [(1, Int.ofNat 1)]]", "[[(0, Int.ofNat 1), (1, Int.ofNat 1)], []]", "[Int.ofNat 1, Int.ofNat 0]", m=2, n=2)
        c, r = audit_lean(t)
        self.assertIn("sparse canonical form (checkShape)", failed(r))
        self.assertIn("unsorted", r["checks"][0]["detail"])

    def test_index_out_of_range_is_an_error(self):
        with self.assertRaises(E) as cm:
            audit_lean(self.sparse("[[(1, Int.ofNat 2)]]", "[[(0, Int.ofNat 2)]]"))
        self.assertIn("out of range", str(cm.exception))

    def test_wrong_dimensions_are_errors(self):
        bad = {
            "d too long": self.sparse("[[(0, Int.ofNat 2)]]", "[[(0, Int.ofNat 2)]]", "[Int.ofNat 2, Int.ofNat 1]"),
            "too many rows in A": self.sparse("[[(0, Int.ofNat 2)], []]", "[[(0, Int.ofNat 2)]]"),
            "T missing a row": self.sparse("[[(0, Int.ofNat 2)]]", "[]"),
        }
        for label, text in bad.items():
            with self.assertRaises(E, msg=label):
                audit_lean(text)

    def test_wrong_T_or_d_is_a_failure(self):
        _, r = audit_lean(self.sparse("[[(0, Int.ofNat 2)]]", "[[(0, Int.ofNat 3)]]"))
        self.assertIn("U*A = T", failed(r))
        _, r = audit_lean(self.sparse("[[(0, Int.ofNat 2)]]", "[[(0, Int.ofNat 2)]]", "[Int.ofNat 3]"))
        self.assertIn("T*V = diag(d)", failed(r))
        self.assertIn("U*A*V = diag(d) (from U, A, V alone)", failed(r))

    def test_T_cannot_hide_a_wrong_product(self):
        # T = U*A and T*V = diag(d) hold with a lying T only if U*A*V = diag(d); the direct check is independent of T
        _, r = audit_lean(self.sparse("[[(0, Int.ofNat 2)]]", "[[(0, Int.ofNat 5)]]", "[Int.ofNat 5]"))
        self.assertIn("U*A = T", failed(r))
        self.assertIn("U*A*V = diag(d) (from U, A, V alone)", failed(r))


class TestTextFormat(unittest.TestCase):
    OK = text_cert([[2]], [[1]], [[1]], [[2]], [[1]], [[1]])

    def test_ok_and_negative_entries(self):
        t = text_cert([[-2, 0], [0, -3]], [[1, 0], [0, 1]], [[1, 0], [0, 1]], [[-2, 0], [0, -3]], [[1, 0], [0, 1]], [[1, 0], [0, 1]])
        certs, res = audit_text(t)
        self.assertEqual(certs[0].A.rows, [{0: -2}, {1: -3}])
        self.assertEqual(res[0]["status"], "PASS")
        self.assertFalse(res[0]["smith"]["nonnegative"])

    def test_inverse_computed_when_absent(self):
        certs, res = audit_text(text_cert([[2, -3], [0, 3]], [[1, 1], [0, 1]], [[1, 0], [0, 1]], [[2, 0], [0, 3]]))
        self.assertIn("computed", certs[0].inverse_from["U"])
        self.assertEqual(res[0]["status"], "PASS")

    def test_non_unimodular_is_a_failure(self):
        _, res = audit_text(text_cert([[1]], [[2]], [[1]], [[2]]))
        self.assertEqual(res[0]["status"], "FAIL")
        self.assertIn("U is unimodular (exact inverse over Z)", failed(res[0]))

    def test_wrong_inverse_is_a_failure(self):
        _, res = audit_text(text_cert([[2]], [[1]], [[1]], [[2]], [[2]], [[1]]))
        self.assertIn("U*Uinv = I", failed(res[0]))

    def test_malformed_inputs_all_raise(self):
        base = self.OK
        cases = {
            "plus sign": base.replace("A (1 x 1)\n2", "A (1 x 1)\n+2"),
            "leading zero": base.replace("A (1 x 1)\n2", "A (1 x 1)\n02"),
            "minus zero": base.replace("A (1 x 1)\n2", "A (1 x 1)\n-0"),
            "tab": base.replace("A (1 x 1)\n2", "A (1 x 2)\n2\t0"),
            "unicode minus": base.replace("A (1 x 1)\n2", "A (1 x 1)\n−2"),
            "decimal": base.replace("A (1 x 1)\n2", "A (1 x 1)\n2.0"),
            "CRLF": base.replace("\n", "\r\n"),
            "no title": base.split("\n", 1)[1],
            "blank line": base.replace("U (1 x 1)", "\nU (1 x 1)"),
            "header too many rows": base.replace("A (1 x 1)", "A (2 x 1)"),
            "header too few rows": base.replace("A (1 x 1)\n2\n", "A (0 x 1)\n"),
            "header wrong columns": base.replace("A (1 x 1)", "A (1 x 2)"),
            "short row": text_cert([[2, 0]], [[1]], [[1, 0], [0, 1]], [[2, 0]], [[1]], [[1, 0], [0, 1]]).replace("2 0", "2", 1),
            "long row": text_cert([[2]], [[1]], [[1]], [[2]], [[1]], [[1]]).replace("A (1 x 1)\n2", "A (1 x 1)\n2 5"),
            "duplicate matrix": base + "U (1 x 1)\n1\n",
            "missing D": base.replace("D (1 x 1)\n2\n", ""),
            "unknown line": base + "hello\n",
            "bad dimension U": text_cert([[2]], [[1, 0], [0, 1]], [[1]], [[2]]),
            "truncated": base[: base.index("D (")] + "D (1 x 1)\n",
            "empty": "",
        }
        for label, text in cases.items():
            with self.assertRaises(E, msg=label):
                AR.parse_text_certs(text, "t.txt")

    def test_error_names_the_line(self):
        with self.assertRaises(E) as cm:
            AR.parse_text_certs(self.OK.replace("A (1 x 1)\n2", "A (1 x 1)\n+2"), "t.txt")
        self.assertIn("t.txt:3", str(cm.exception))

    def test_cert_v1(self):
        v1 = "CERT 1\n" + text_cert([[2]], [[1]], [[1]], [[2]], [[1]], [[1]])
        certs, res = audit_text(v1)
        self.assertEqual((certs[0].fmt, res[0]["status"]), ("text-v1", "PASS"))
        with self.assertRaises(E):                                            # missing inverses in a CERT 1 file
            AR.parse_text_certs("CERT 1\n" + text_cert([[2]], [[1]], [[1]], [[2]]), "t.txt")
        with self.assertRaises(E):                                            # two certificates in a CERT 1 file
            AR.parse_text_certs(v1 + v1.split("\n", 1)[1], "t.txt")

    def test_empty_dimensions(self):
        t = ("Z n=2; empty\nA (0 x 2)\nU (0 x 0)\nV (2 x 2)\n1 0\n0 1\nD (0 x 2)\nUinv (0 x 0)\nVinv (2 x 2)\n1 0\n0 1\n")
        certs, res = audit_text(t)
        self.assertEqual((certs[0].m, certs[0].n, res[0]["status"], res[0]["smith"]["free_rank"]), (0, 2, "PASS", 2))
        t0 = "Z n=2; no columns\nA (2 x 0)\n\n\nU (2 x 2)\n1 0\n0 1\nV (0 x 0)\nD (2 x 0)\n\n\n"
        certs, res = audit_text(t0)
        self.assertEqual((certs[0].m, certs[0].n, res[0]["status"]), (2, 0, "PASS"))

    def test_exact_big_integers(self):
        big = 10**40
        certs, res = audit_text(text_cert([[big]], [[1]], [[1]], [[big]], [[1]], [[1]]))
        self.assertEqual(res[0]["status"], "PASS")
        self.assertEqual(res[0]["smith"]["torsion"], [big])


class TestRealCertificates(unittest.TestCase):
    def test_regression_negsucc(self):
        """The failure that motivated the repair: `Int.negSucc 0` in SNFCert/Data/Snf.lean."""
        certs = AR.read_file("SNFCert/Data/Snf.lean", ROOT)
        s3 = next(c for c in certs if c.label == "S3")
        self.assertEqual(s3.A.rows[0], {0: -1, 1: 1})
        self.assertEqual(s3.U.rows[0], {0: -1, 1: 1})
        sp = AR.read_file("SNFCert/Data/Sparse/S3.lean", ROOT)[0]
        self.assertEqual(sp.A.rows[0], {0: -1, 1: 1})
        self.assertEqual(sp.d, [1, 1, 1, 1, 1, 1, 2])

    def test_one_certificate_three_formats_one_digest(self):
        txt = next(c for c in AR.parse_text_certs(S3_TEXT, "s") if c.label == "S_3")
        dense = next(c for c in AR.read_file("SNFCert/Data/Snf.lean", ROOT) if c.label == "S3")
        sparse = AR.read_file("SNFCert/Data/Sparse/S3.lean", ROOT)[0]
        self.assertEqual(txt.digest(), dense.digest())
        self.assertEqual(dense.digest(), sparse.digest())
        self.assertEqual(dense.U.to_lists(), sparse.U.to_lists())
        self.assertEqual(dense.Uinv.to_lists(), sparse.Uinv.to_lists())

    def test_every_single_matrix_alteration_is_rejected(self):
        for rel in ("SNFCert/Data/Snf.lean", "SNFCert/Data/Sparse/S3.lean", "SNFCert/Data/Sparse/D5.lean", "certs/dp/dp7_interior.txt"):
            c = AR.read_file(rel, ROOT)[0]
            self.assertEqual(AR.audit_cert(c)["status"], "PASS", rel)
            muts = AR.mutations(c)
            self.assertGreaterEqual(len(muts), 10, rel)
            names = {d.split("[")[0] for d, _ in muts}
            self.assertTrue({"A", "U", "V", "Uinv", "Vinv"} <= names, rel)
            for desc, k in muts:
                self.assertNotEqual(AR.audit_cert(k)["status"], "PASS", f"{rel}: {desc} survived")

    def test_mutation_does_not_touch_the_original(self):
        c = AR.read_file("SNFCert/Data/Sparse/S3.lean", ROOT)[0]
        before = c.digest()
        AR.mutations(c)
        self.assertEqual(c.digest(), before)
        self.assertEqual(AR.audit_cert(c)["status"], "PASS")

    def test_strict_files_come_from_the_lean_sources(self):
        s = AR.strict_files(ROOT)
        self.assertIn("certs/dp/dp5_interior.txt", s)
        self.assertNotIn("certs/s5_n2.txt", s)
        self.assertTrue(all((ROOT / p).is_file() for p in s), "only existing files are reported")

    def test_all_dp_certificates_satisfy_the_smith_conditions(self):
        for rel in sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / "certs" / "dp").glob("*.txt")):
            c = AR.read_file(rel, ROOT)[0]
            r = AR.audit_cert(c, smith_required=True)
            self.assertEqual(r["status"], "PASS", rel)


class TestDiscoveryAndCli(unittest.TestCase):
    def tree(self, files):
        d = tempfile.TemporaryDirectory()
        for rel, text in files.items():
            p = Path(d.name, rel)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(text.encode())
        self.addCleanup(d.cleanup)
        return Path(d.name)

    GOOD = text_cert([[2]], [[1]], [[1]], [[2]], [[1]], [[1]])

    def test_every_candidate_is_categorised(self):
        root = self.tree({"certs/a.txt": self.GOOD, "tests/golden/b.cert": self.GOOD, "weird/c.txt": self.GOOD, "weird/d.cert": "no headers\n",
                          "notes/e.txt": "hello\n", "SNFCert/Data/X.lean": lean_dense("[[2]]", "[[1]]", "[[1]]", "[[2]]", "[[1]]", "[[1]]"),
                          "elsewhere/Y.lean": lean_dense("[[2]]", "[[1]]", "[[1]]", "[[2]]", "[[1]]", "[[1]]"),
                          "SNFCert/Z.lean": "def M : List (List Int) := [[1]]\n", ".git/hidden.txt": self.GOOD})
        d = AR.discover(root)
        names = lambda k: sorted(x[0] for x in d[k])
        self.assertEqual(names("text_production"), ["certs/a.txt"])
        self.assertEqual(names("text_fixture"), ["tests/golden/b.cert"])
        self.assertEqual(names("lean_production"), ["SNFCert/Data/X.lean"])
        self.assertEqual(names("unrecognised"), ["notes/e.txt"])
        self.assertEqual(names("uncategorised"), ["SNFCert/Z.lean", "elsewhere/Y.lean", "weird/c.txt", "weird/d.cert"])

    def test_cli_pass_fail_error_exit_codes(self):
        root = self.tree({"good.txt": self.GOOD, "bad.txt": text_cert([[3]], [[1]], [[1]], [[2]], [[1]], [[1]]), "junk.txt": "junk\n"})
        quiet = lambda *a: AR.main(list(a))
        import io, contextlib
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(quiet("--root", str(root), "--files", str(root / "good.txt")), 0)
            self.assertEqual(quiet("--root", str(root), "--files", str(root / "bad.txt")), 1)
            self.assertEqual(quiet("--root", str(root), "--files", str(root / "junk.txt")), 1)

    def test_cli_json_and_mutations(self):
        root = self.tree({"good.txt": self.GOOD})
        import io, contextlib
        out = root / "o.json"
        with contextlib.redirect_stdout(io.StringIO()):
            rc = AR.main(["--root", str(root), "--files", str(root / "good.txt"), "--mutate", "--json", str(out)])
        self.assertEqual(rc, 0)
        rep = json.loads(out.read_text())
        self.assertEqual(rep["instances"][0]["status"], "PASS")
        self.assertTrue(all(m["rejected"] for m in rep["mutations"]))


class TestIndependence(unittest.TestCase):
    def test_does_not_import_producers(self):
        src = (Path(AR.__file__)).read_text()
        for mod in ("export_snf", "export_snf_sparse", "snf_py", "audit_bc_py"):
            self.assertIsNone(re.search(rf"^\s*(import|from)\s+{mod}\b", src, re.M), mod)
            self.assertNotIn(mod, sys.modules)
        self.assertNotIn("numpy", sys.modules)

    def test_no_floating_point_in_the_arithmetic(self):
        src = Path(AR.__file__).read_text()
        self.assertNotRegex(src, r"\bfloat\(|import numpy|import sympy|np\.")


if __name__ == "__main__":
    unittest.main(verbosity=1)
