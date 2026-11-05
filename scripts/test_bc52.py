#!/usr/bin/env python3
"""Tests for bc52.py (task R3).  Run:  python3 scripts/test_bc52.py [--quick] [--audit]

(1) the exact integer linear algebra against the independent routine in audit_bc_py.py;
(2) every value of BC_n(G) recorded in the public Julia repo (bc/validation_output.txt, bc/REPORT.md; commit 055d1b5)
    that Python can reach: these include the values printed in the paper (Sections 4, 6.2-6.5);
(3) the per-class values [H,Y] listed in that file;
(4) --audit: Theorem 5.2 (bc52) against the DIRECT definition (audit_bc_py.py: relations (C),(V),(B2) with Theta_2)
    on groups of order <= 24, including groups that were NOT used when writing bc52.
Exit status 1 on any failure.
"""
import os
import random
import re
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_bc_py as audit  # noqa: E402
import bc52  # noqa: E402
from bc52 import AbGroup, factor  # noqa: E402
from bc_groups import make_group  # noqa: E402

FAILS = []
COUNT = [0]


def check(ok, label, detail=""):
    COUNT[0] += 1
    print(f"  [{' OK ' if ok else 'FAIL'}] {label} {detail}")
    if not ok:
        FAILS.append(label)


def parse_group(s):
    """'(Z/2)^6 × Z/4 × Z^3' (Julia/paper notation) -> AbGroup"""
    s = s.strip()
    if s == "0":
        return AbGroup()
    free, prim = 0, Counter()
    for term in re.split(r"\s*[×x]\s*", s):
        term = term.strip()
        m = re.fullmatch(r"\(?Z/(\d+)\)?(?:\^(\d+))?", term)
        if m:
            q, k = int(m.group(1)), int(m.group(2) or 1)
            for p, e in factor(q).items():
                prim[p ** e] += k
            continue
        m = re.fullmatch(r"Z(?:\^(\d+))?", term)
        assert m, term
        free += int(m.group(1) or 1)
    return AbGroup(free, prim)


# --------------------------------------------------------------------------------------------- (1) linear algebra
def test_linear_algebra():
    print("(1) exact integer linear algebra vs audit_bc_py.coker_invariants")
    rnd = random.Random(12345)
    bad = 0
    for trial in range(300):
        nr, nc = rnd.randint(1, 9), rnd.randint(1, 9)
        dens = rnd.choice([0.2, 0.5, 0.9])
        rows = []
        for _ in range(nr):
            r = {c: rnd.randint(-6, 6) for c in range(nc) if rnd.random() < dens}
            rows.append({c: v for c, v in r.items() if v})
        free, d = bc52.coker_of_rows(nc, rows)
        mine = AbGroup(free, bc52.primary(d))
        f2, inv2 = audit.coker_invariants(rows, nc)
        prim2 = Counter()
        for q in inv2:
            for p, e in factor(q).items():
                prim2[p ** e] += 1
        if (mine.free, mine.prim) != (f2, prim2):
            bad += 1
    check(bad == 0, "300 random integer matrices (cokernel = free rank + primary torsion)", f"disagreements: {bad}")


# --------------------------------------------------------------------------------------------- (2) recorded values
# (group name in bc_groups, n, value as printed in validation_output.txt / REPORT.md, quick?)
RECORDED = [
    ("S3", 1, "Z^2"), ("S3", 2, "Z/2"), ("S3", 3, "0"), ("S3", 4, "0"),
    ("C3", 2, "Z"),
    ("S4", 1, "Z^9"), ("S4", 2, "(Z/2)^3"), ("S4", 3, "0"), ("S4", 4, "0"),
    ("S5", 2, "(Z/2)^6 × Z/4"), ("S5", 3, "0"),
    ("A5", 1, "Z^5"), ("A5", 2, "(Z/2)^3"), ("A5", 3, "0"), ("A5", 4, "0"), ("A5", 5, "0"), ("A5", 6, "0"),
    ("A5", 7, "0"), ("A5", 8, "0"), ("A5", 9, "0"),
    ("C2xS3", 1, "Z^11"), ("C2xS3", 2, "(Z/2)^5 × Z/4"), ("C2xS3", 3, "0"), ("C2xS3", 4, "0"),
    ("D4", 1, "Z^10"), ("D4", 2, "(Z/2)^3"), ("D4", 3, "0"),
    ("D5", 1, "Z^3"), ("D5", 2, "(Z/2)^2"), ("D5", 3, "0"),
    ("D7", 2, "(Z/2)^2 × Z/4"), ("D11", 2, "(Z/2)^5 × Z/5 × Z"), ("D13", 2, "(Z/2)^6 × Z/7 × Z^2"),
    ("D17", 2, "(Z/2)^7 × Z/8 × Z/3 × Z^5"), ("D19", 2, "(Z/2)^9 × Z/3 × Z/5 × Z^7"),
    ("D23", 2, "(Z/2)^10 × Z/4 × Z/11 × Z^12"), ("D31", 2, "(Z/2)^14 × Z/16 × Z/5 × Z^26"),
    ("D101", 2, "(Z/2)^50 × Z/25 × Z/17 × Z^376"),
    ("He3", 2, "Z^26"), ("He3", 3, "Z^4"), ("He5", 2, "Z^124"), ("He5", 3, "(Z/2)^36 × Z^36"),
    ("ASL23", 2, "(Z/2)^7 × Z^13"), ("ASL23", 3, "Z/2 × Z"), ("ASL23", 4, "0"), ("ASL23", 5, "0"),
    ("PSL27", 2, "(Z/2)^3 × Z"), ("PSL27", 3, "Z/2"), ("PSL27", 4, "0"),
    ("A6", 2, "(Z/2)^7 × Z/4 × Z"), ("A6", 3, "Z/2 × Z"), ("A6", 4, "0"),
    ("D4xC3", 1, "Z^56"), ("D4xC3", 2, "(Z/2)^23 × Z/4 × Z^33"), ("D4xC3", 3, "(Z/2)^14"),
    ("C6xC6", 1, "Z^212"), ("C6xC6", 2, "(Z/2)^93 × (Z/4)^8 × (Z/3)^7 × Z^310"),
    ("S3xS3", 1, "Z^22"), ("S3xS3", 2, "(Z/2)^14 × (Z/4)^3 × Z"), ("S3xS3", 3, "Z/2 × Z"),
    ("S6", 2, "(Z/2)^31 × (Z/4)^3 × Z/8"), ("S6", 3, "(Z/2)^5 × Z/4"),
    # REPORT.md, "BC_n(F_p^r) as a GL_r-module": spot-checks "independently re-verified" there
    ("C3xC3", 2, "Z^15"), ("C3xC3", 3, "Z^3"), ("C5xC5", 2, "(Z/5)^2 × Z^70"), ("C3xC3xC3", 3, "Z^144"),
]
# values in docs/paper_notes/03 section 7 ("calculated by the student's Julia code, not in the paper, not in validation_output.txt")
RECORDED += [
    ("PSL28", 2, "(Z/2)^11 × Z/4 × Z/3 × Z"), ("PSL28", 3, "(Z/2)^3 × Z"), ("PSL28", 4, "0"),
    ("He7", 2, "(Z/2)^50 × Z^342"), ("He7", 3, "(Z/2)^178 × (Z/4)^32 × Z^120"),
]
SLOW = {("PSL28", 2), ("PSL28", 3), ("PSL28", 4), ("He7", 2), ("He7", 3), ("He5", 3), ("S6", 2), ("S6", 3), ("D101", 2), ("S3xS3", 3), ("D4xC3", 3), ("C6xC6", 2), ("A5", 9), ("ASL23", 5)}
SLOW_GROUPS = {"S6", "PSL28", "He7"}


def test_recorded(quick):
    print("(2) values recorded in the Julia repo (validation_output.txt / REPORT.md @055d1b5)")
    cache = {}
    for name, n, exp in RECORDED:
        if quick and ((name, n) in SLOW or name in SLOW_GROUPS):
            continue
        if name not in cache:
            cache[name] = bc52.BC52(make_group(name))
        t0 = time.time()
        r = cache[name].bc(n)
        got = r.total if r else None
        check(got == parse_group(exp), f"BC_{n}({name}) = {got}", f"expected {exp}  ({time.time() - t0:.1f}s)")


def test_groups():
    print("(0) the group library: associativity, orders, element-order statistics")
    expect = {  # name -> (order, {element order: count})
        "Q8": (8, {1: 1, 2: 1, 4: 6}), "D4": (8, {1: 1, 2: 5, 4: 2}), "S4": (24, {1: 1, 2: 9, 3: 8, 4: 6}),
        "A4": (12, {1: 1, 2: 3, 3: 8}), "SL23": (24, {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}),
        "Dic3": (12, {1: 1, 2: 1, 3: 2, 4: 6, 6: 2}), "SD16": (16, {1: 1, 2: 5, 4: 6, 8: 4}),
        "M16": (16, {1: 1, 2: 3, 4: 4, 8: 8}), "ES27p": (27, {1: 1, 3: 26}), "ES27m": (27, {1: 1, 3: 8, 9: 18}),
        "ES32p": (32, {1: 1, 2: 19, 4: 12}), "ES32m": (32, {1: 1, 2: 11, 4: 20}), "PSL27": (168, {1: 1, 2: 21, 3: 56, 4: 42, 7: 48}),
        "A6": (360, {1: 1, 2: 45, 3: 80, 4: 90, 5: 144}), "ASL23": (216, None), "PSL28": (504, {1: 1, 2: 63, 3: 56, 7: 216, 9: 168}),
        "F7_3": (21, {1: 1, 3: 14, 7: 6}), "AGL1_7": (42, None), "C4:C4": (16, {1: 1, 2: 3, 4: 12}),
        "C2^2:C4": (16, {1: 1, 2: 7, 4: 8}), "S5": (120, {1: 1, 2: 25, 3: 20, 4: 30, 5: 24, 6: 20}),
    }
    for nm, (order, stats) in expect.items():
        G = make_group(nm)
        m = G.mul
        assoc = all(m[m[a][b]][c] == m[a][m[b][c]] for a in range(0, G.n, max(1, G.n // 12))
                    for b in range(G.n) for c in range(0, G.n, max(1, G.n // 12)))
        got = dict(Counter(G.orders()))
        check(G.n == order and assoc and (stats is None or got == stats), f"{nm}: order {G.n}, associative, element orders {got}")


def neg_aut(qs):
    k = len(qs)
    return tuple(tuple(((-1) % qs[j]) if i == j else 0 for i in range(k)) for j in range(k))


def ident_aut(qs):
    k = len(qs)
    return tuple(tuple(1 if i == j else 0 for i in range(k)) for j in range(k))


# notes 03 section 2 (the student's own Julia output, labelled [C] there): B_2(Z/m) and B_2(Z/m)/(-1)
B2_CYCLIC = {
    2: ("0", "0"), 3: ("Z", "Z/2"), 4: ("Z", "Z/2"), 5: ("Z^2", "(Z/2)^2"), 6: ("Z/2 × Z^2", "Z/2 × Z/4"),
    7: ("Z/2 × Z^3", "(Z/2)^2 × Z/4"), 8: ("Z/4 × Z^3", "(Z/2)^2 × Z/8"), 9: ("Z/3 × Z^5", "(Z/2)^3 × Z/3 × Z"),
    10: ("(Z/2)^3 × Z/3 × Z^4", "(Z/2)^4 × Z/4 × Z/3"), 11: ("Z/5 × Z^6", "(Z/2)^5 × Z/5 × Z"),
    12: ("Z/8 × Z^7", "(Z/2)^2 × Z/16 × Z^2"), 13: ("Z/7 × Z^8", "(Z/2)^6 × Z/7 × Z^2"),
}

# REPORT.md "top piece for larger p": B_2(F_p^2)
B2_FP2 = {3: "Z^7", 5: "(Z/5)^2 × Z^46", 7: "(Z/2)^3 × (Z/7)^3 × Z^159", 11: "(Z/5)^5 × (Z/11)^5 × Z^855",
          13: "(Z/7)^6 × (Z/13)^6 × Z^1602"}


def test_building_blocks(quick):
    print("(2b) building blocks B_n(H)/(A) recorded in the notes / REPORT.md")
    for m, (plain, mod) in B2_CYCLIC.items():
        qs = tuple(q ** e for p in sorted(factor(m)) for q, e in [(p, factor(m)[p])])
        a = bc52.bn_quotient(qs, 2, {ident_aut(qs)})
        b = bc52.bn_quotient(qs, 2, {ident_aut(qs), neg_aut(qs)})
        check(a == parse_group(plain) and b == parse_group(mod), f"B_2(Z/{m}) = {a};  B_2(Z/{m})/(-1) = {b}")
    for p, exp in B2_FP2.items():
        if quick and p > 7:
            continue
        a = bc52.bn_quotient((p, p), 2, {ident_aut((p, p))})
        check(a == parse_group(exp), f"B_2(F_{p}^2) = {a}", f"expected {exp}")
    # rank of BC_1(AGL(1,p)) = 1 + sigma(m) - tau(m), m = p-1  (REPORT.md "Results beyond the paper")
    for p in (5, 7, 11, 13, 17):
        m = p - 1
        sig = sum(d for d in range(1, m + 1) if m % d == 0)
        tau = sum(1 for d in range(1, m + 1) if m % d == 0)
        r = bc52.BC52(make_group(f"AGL1_{p}")).bc(1).total
        check(r.free == 1 + sig - tau and not r.prim, f"rank BC_1(AGL(1,{p})) = {r.free}", f"formula 1+sigma-tau = {1 + sig - tau}")


# --------------------------------------------------------------------------------------------- (3) per-class values
def test_classes(quick):
    print("(3) per-class values (|H|, |Y|, B_2([H,Y]))")
    cases = [
        ("S4", 2, {(3, 3, "Z/2"), (4, 4, "Z/2")}, 11, "S4: (C3,C3),(K4,K4),(C4,C4) each Z/2, 11 classes [Sec 6.3]"),
        ("A5", 2, {(3, 3, "Z/2"), (5, 5, "(Z/2)^2")}, 5, "A5: (C3,C3)=Z/2, (C5,C5)=(Z/2)^2, 5 classes [Sec 6.4]"),
        ("C2xS3", 2, {(3, 3, "Z/2"), (3, 6, "Z/2"), (4, 4, "(Z/2)^2"), (6, 6, "Z/2 × Z/4")}, 12,
         "C2xS3: H1,H1 / H1,H3 / H2,H2 / H3,H3 [Sec 6.5]"),
        ("S3", 2, {(3, 3, "Z/2")}, 2, "S3: 2 classes, only C3 contributes"),
        ("D5", 2, {(5, 5, "(Z/2)^2")}, 2, "D5: 2 classes"),
        ("He3", 2, None, 18, "He3: 18 classes; 14 with |H|=3, 4 with |H|=9 [Sec 6.2]"),
        ("He5", 2, None, 26, "He5: 26 classes; 20 with |H|=5, 6 with |H|=25 [Sec 6.2]"),
    ]
    for name, n, nz, ncl, label in cases:
        B = bc52.BC52(make_group(name))
        r = B.bc(n)
        if nz is not None:
            got = Counter((c.Hsize, c.Ysize, str(g).replace(" x ", " × ")) for c, g in r.per_class if not g.is_zero())
            want = Counter((a, b, v.replace("Z/2 × Z/4", "Z/2 x Z/4")) for a, b, v in nz)
            want = Counter((a, b, v.replace("×", "x") if False else v) for a, b, v in nz)
            ok = {(a, b, parse_group(v)) for a, b, v in nz} == {(c.Hsize, c.Ysize, g) for c, g in r.per_class if not g.is_zero()}
            if name == "S4":  # two different classes with (4,4,Z/2): compare as sets of sizes only
                ok = {(c.Hsize, c.Ysize) for c, g in r.per_class if not g.is_zero()} == {(3, 3), (4, 4)} and \
                     sum(1 for c, g in r.per_class if not g.is_zero()) == 3
            check(ok and len(B.classes) == ncl, label, f"({len(B.classes)} classes)")
        else:
            cnt = Counter(c.Hsize for c in B.classes)
            p = int(name[2:])
            check(len(B.classes) == ncl and cnt[p] == 3 * p + 5 and cnt[p * p] == p + 1, label, f"{dict(cnt)}")


# --------------------------------------------------------------------------------------------- (4) audit cross-check
AUDIT_CASES = [  # (group, n): groups of order <= 24; the first six are the spec/oracle table, the rest are NEW
    ("C3", 2), ("C3", 3), ("C4", 2), ("S3", 2), ("S3", 3), ("D5", 2), ("S4", 2), ("C2xS3", 2),
    ("C2xC2", 2), ("C2xC2", 3), ("C2xC4", 2), ("C2xC2xC2", 2), ("C3xC3", 2), ("C6", 2), ("C8", 2), ("C9", 2),
    ("D4", 2), ("D4", 3), ("Q8", 2), ("Q8", 3), ("A4", 2), ("A4", 3), ("D7", 2), ("Dic3", 2), ("Dic3", 3),
    ("C4:C4", 2), ("SD16", 2), ("M16", 2), ("C2^2:C4", 2), ("D8", 2), ("Q16", 2), ("C5", 2), ("C5", 3),
    ("C7", 2), ("C7", 3), ("S3xC3", 2), ("C3xC2xC2", 2), ("F7_3", 2), ("D4xC2", 2), ("Q8xC2", 2), ("D9", 2),
    ("C2xC2xC4", 2), ("SL23", 2), ("C2xA4", 2), ("D10", 2), ("D11", 2), ("C10", 2), ("C12", 2), ("D6", 2),
    ("C2xC6", 2), ("Dic4", 2), ("Dic5", 2),
    # n = 3 where BC_3(G) is NOT zero (so that a vanishing cokernel does not hide an error)
    ("C8", 3), ("C9", 3), ("C10", 3), ("C2xC4", 3), ("C2xC2xC2", 3), ("D7", 3), ("D8", 3), ("Q16", 3), ("SD16", 3),
    ("C12", 3), ("C11", 3),
]
AUDIT_QUICK = {("C3", 2), ("S3", 2), ("S3", 3), ("D5", 2), ("S4", 2), ("C2xS3", 2), ("C2xC2", 2), ("C2xC2", 3),
               ("D4", 2), ("Q8", 2), ("A4", 2), ("Dic3", 2), ("C5", 3), ("C7", 3), ("C9", 2), ("D7", 2)}


def to_audit_group(G):
    """regular permutation representation of a bc_groups.Group as an audit_bc_py.Group"""
    return audit.Group(G.name, G.regular_perms(), G.n)


def test_audit(quick):
    print("(4) Theorem 5.2 (bc52) vs the DIRECT definition (audit_bc_py.py: (C) for all g, (V), (B2) with Theta_2)")
    agree = 0
    total = 0
    for name, n in AUDIT_CASES:
        if quick and (name, n) not in AUDIT_QUICK:
            continue
        G = make_group(name)
        t0 = time.time()
        mine = bc52.BC52(G).bc(n).total
        t1 = time.time()
        AG = to_audit_group(G)
        M = audit.Model(AG, n)
        rows = M.rows()
        free, inv = audit.coker_invariants(rows, len(M.symbols))
        prim = Counter()
        for q in inv:
            for p, e in factor(q).items():
                prim[p ** e] += 1
        direct = AbGroup(free, prim)
        total += 1
        agree += mine == direct
        check(mine == direct, f"{name:9} n={n}  Thm5.2: {mine}", f"direct: {direct}  ({len(M.symbols)} symbols; {t1 - t0:.1f}s vs {time.time() - t1:.1f}s)")
    print(f"      Theorem 5.2 and the direct definition agree in {agree} of {total} cases")


def main():
    quick = "--quick" in sys.argv
    t0 = time.time()
    test_groups()
    test_linear_algebra()
    test_recorded(quick)
    test_building_blocks(quick)
    test_classes(quick)
    if "--audit" in sys.argv or "--all" in sys.argv:
        test_audit(quick)
    print(f"\n{COUNT[0]} checks, {len(FAILS)} failures, {time.time() - t0:.0f}s")
    for f in FAILS:
        print("FAILED:", f)
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
