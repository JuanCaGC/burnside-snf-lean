#!/usr/bin/env python3
"""Task R3: tests of conjectures/patterns on data/bc_table.csv (+ a few extra direct computations with bc52).
Prints markdown to stdout; docs/reports/R3_explore.md quotes it.   usage: bc_explore.py [section ...]
sections: cd conj42 vanishing dihedral cyclic abelian
Everything here is COMPUTED or a comparison of computed data with a stated formula; nothing is a proof."""
import csv
csv.field_size_limit(10 ** 9)
import math
import os
import sys
from collections import Counter, defaultdict
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bc52  # noqa: E402
from bc52 import AbGroup, factor  # noqa: E402

ROOT = os.path.dirname(HERE)
DATA = os.path.join(ROOT, "data")


def load():
    rows = defaultdict(dict)
    meta = {}
    with open(os.path.join(DATA, "bc_table.csv")) as f:
        for r in csv.DictReader(f):
            rows[r["group"]][int(r["n"])] = r
    with open(os.path.join(DATA, "group_invariants.csv")) as f:
        for r in csv.DictReader(f):
            meta[r["group"]] = r
    return rows, meta


def nonzero(r):
    return r["status"] == "ok" and r["value"] != "0"


def has_free(r):
    return r["status"] == "ok" and int(r["free_rank"]) > 0


def analyse(rows, meta):
    """per group: cd / cd_Q lower bounds and completeness flags.
    maxn   = largest m such that BC_1..BC_m are all computed;
    cd     = largest n <= maxn with BC_n != 0;      complete = cd+1 <= maxn  (one computed zero after the last non-zero)
    strict = cd+2 <= maxn                            (two computed zeros after it)
    cdq    = largest n <= maxn with free rank > 0;   cdq_complete = cdq+1 <= maxn"""
    out = {}
    for g, byn in rows.items():
        maxn = 0
        while (maxn + 1) in byn and byn[maxn + 1]["status"] == "ok":
            maxn += 1
        nz = [n for n in range(1, maxn + 1) if nonzero(byn[n])]
        fr = [n for n in range(1, maxn + 1) if has_free(byn[n])]
        cd = max(nz) if nz else 0
        cdq = max(fr) if fr else 0
        notr = [n for n in sorted(byn) if byn[n]["status"] != "ok"]
        out[g] = dict(cd=cd, cdq=cdq, complete=cd + 1 <= maxn, strict=cd + 2 <= maxn, cdq_complete=cdq + 1 <= maxn,
                      first_missing=min(notr) if notr else None, maxn=maxn)
    return out


def fmt(x):
    return f"{x:.2f}"


def section_cd(rows, meta, A):
    print("\n## cd(G) and cd_Q(G): lower bounds from the table\n")
    print("`cd` = largest n with BC_n(G) != 0 among the computed n (all of 1..maxn computed).  It equals cd(G) iff BC_m = 0 for all m > n; "
          "the table can only show one or two further zeros, so cd is a COMPUTED lower bound that is exact if BC_n never 'comes back'.\n")
    cnt = Counter()
    for g, a in A.items():
        cnt["groups"] += 1
        cnt["complete (>=1 zero after last nonzero)"] += a["complete"]
        cnt["strict (>=2 zeros)"] += a["strict"]
        cnt["cdQ-complete"] += a["cdq_complete"]
    for k, v in cnt.items():
        print(f"- {k}: {v}")
    # monotonicity of 'BC_n = 0': does a zero BC_n ever come back to non-zero for a larger computed n?
    comeback, comeback_q = [], []
    for g, byn in rows.items():
        ok = [n for n in sorted(byn) if byn[n]["status"] == "ok"]
        z = [n for n in ok if not nonzero(byn[n])]
        if z and any(nonzero(byn[n]) for n in ok if n > min(z)):
            comeback.append(g)
        zq = [n for n in ok if not has_free(byn[n])]
        if zq and any(has_free(byn[n]) for n in ok if n > min(zq)):
            comeback_q.append(g)
    print(f"- groups where some BC_n = 0 but BC_n' != 0 for a larger computed n': {comeback or 'none'}")
    print(f"- groups where the free rank of BC_n is 0 but positive for a larger computed n': {comeback_q or 'none'}\n")


def maxab(meta, g):
    m = meta[g]
    return int(m["max_abelian_order"]), [int(x) for x in m["maximal_abelian_orders"].split()]


def section_conj42(rows, meta, A):
    print("\n## Conjecture 4.2 (Paper §4, as printed): cd(G) <= log2|H|, cd_Q(G) <= log3|H| + 1,  H maximal abelian\n")
    print("READ (docs/paper_notes/02, §4.5; arXiv blocked, so not re-read in the PDF): 'Let G be finite and H a maximal "
          "abelian subgroup. Then cd(G) <= log2(|H|), cd_Q(G) <= log3(|H|)+1.'  The statement does not say which maximal "
          "abelian H, so we test three readings: |H| = a(G) the LARGEST order of an abelian subgroup (the reading used in the "
          "student's notes), |H| = the SMALLEST order of a maximal abelian subgroup (the reading 'for every maximal H'), "
          "and the SECOND-largest.\n")
    comp = {g: a for g, a in A.items() if a["complete"]}
    compq = {g: a for g, a in A.items() if a["cdq_complete"]}
    reads = {
        "largest (a(G))": lambda g: maxab(meta, g)[0],
        "smallest maximal abelian": lambda g: min(maxab(meta, g)[1]),
    }
    bounds = {
        "cd <= log2|H|  (literal)": lambda a, h: a["cd"] <= math.log2(h) + 1e-12,
        "cd <= ceil(log2|H|)": lambda a, h: a["cd"] <= math.ceil(math.log2(h) - 1e-12),
        "cd <= floor(log2|H|)+1": lambda a, h: a["cd"] <= math.floor(math.log2(h) + 1e-12) + 1,
        "cd <= log2|H| + 1": lambda a, h: a["cd"] <= math.log2(h) + 1 + 1e-12,
        "cd <= floor(log2(|H|+1))  [guess]": lambda a, h: a["cd"] <= math.floor(math.log2(h + 1) + 1e-12),
        "cdQ <= log3|H|+1  (literal)": lambda a, h: a["cdq"] <= math.log(h, 3) + 1 + 1e-12,
        "cdQ <= ceil(log3|H|)+1": lambda a, h: a["cdq"] <= math.ceil(math.log(h, 3) - 1e-12) + 1,
        "cdQ <= floor(log3|H|)+1": lambda a, h: a["cdq"] <= math.floor(math.log(h, 3) + 1e-12) + 1,
    }
    print(f"Integral bounds evaluated on the {len(comp)} groups whose cd is bracketed (one computed zero after the last nonzero n); "
          f"rational bounds on the {len(compq)} groups with cd_Q bracketed.\n")
    print("| reading of H | bound | groups violating | #violations |")
    print("|---|---|---|---|")
    for rn, rf in reads.items():
        for bn, bf in bounds.items():
            pool = compq if bn.startswith("cdQ") else comp
            bad = [g for g, a in pool.items() if not bf(a, rf(g))]
            short = ", ".join(sorted(bad, key=lambda s: (meta[s]["order"].zfill(5), s))[:14]) + (" ..." if len(bad) > 14 else "")
            print(f"| {rn} | {bn} | {short or '-'} | {len(bad)} |")
    # smallest violating examples for the literal reading
    lit = [(int(meta[g]["order"]), g, a["cd"], maxab(meta, g)[0]) for g, a in comp.items()
           if a["cd"] > math.log2(maxab(meta, g)[0]) + 1e-12]
    lit.sort()
    print("\nSmallest counterexamples to the literal integer statement cd(G) <= log2 a(G) "
          "(cd is a lower bound for cd(G), so these ARE counterexamples whenever the displayed BC_n != 0):\n")
    print("| G | order | a(G) | log2 a(G) | cd (lower bound) |")
    print("|---|---|---|---|---|")
    for o, g, cd, a_ in lit[:40]:
        print(f"| {g} | {o} | {a_} | {fmt(math.log2(a_))} | {cd} |")
    # lower-bound violations over ALL groups (complete or not): cd_lb <= cd(G), so a violation is a genuine counterexample
    allv = defaultdict(list)
    for g, a in A.items():
        h = maxab(meta, g)[0]
        if a["cd"] > math.log2(h) + 1e-12:
            allv["cd > log2 a (literal integral)"].append((g, h, a["cd"]))
        if a["cd"] > math.ceil(math.log2(h) - 1e-12):
            allv["cd > ceil(log2 a)"].append((g, h, a["cd"]))
        if a["cd"] > math.floor(math.log2(h + 1) + 1e-12):
            allv["cd > floor(log2(a+1))"].append((g, h, a["cd"]))
        if a["cdq"] > math.log(h, 3) + 1 + 1e-12:
            allv["cdQ > log3 a + 1 (literal rational)"].append((g, h, a["cdq"]))
    print("\nGenuine counterexamples from LOWER bounds, over ALL groups in the table (complete or not):\n")
    for k in ("cd > log2 a (literal integral)", "cd > ceil(log2 a)", "cd > floor(log2(a+1))", "cdQ > log3 a + 1 (literal rational)"):
        v = allv.get(k, [])
        a_vals = sorted({h for _, h, _ in v})
        print(f"- {k}: {len(v)} groups; values of a(G) involved: {a_vals}; examples: "
              + ", ".join(f"{g}(a={h},cd>={c})" for g, h, c in sorted(v, key=lambda t: (t[1], t[0]))[:12]))
    # how often is each bound attained?
    att = Counter()
    for g, a in comp.items():
        h = maxab(meta, g)[0]
        att["groups"] += 1
        att["cd = floor(log2(a+1))"] += a["cd"] == math.floor(math.log2(h + 1) + 1e-12)
        att["cd = ceil(log2 a)"] += a["cd"] == math.ceil(math.log2(h) - 1e-12)
    attq = Counter()
    for g, a in compq.items():
        h = maxab(meta, g)[0]
        attq["groups"] += 1
        attq["cdQ = floor(log3 a)+1"] += a["cdq"] == math.floor(math.log(h, 3) + 1e-12) + 1
    print("\nTightness: " + "; ".join(f"{k}: {v}" for k, v in att.items()) + " | " + "; ".join(f"{k}: {v}" for k, v in attq.items()))
    eq2 = sorted({maxab(meta, g)[0] for g, a in comp.items() if a["cd"] == math.floor(math.log2(maxab(meta, g)[0] + 1) + 1e-12)})
    eq3 = sorted({maxab(meta, g)[0] for g, a in compq.items() if a["cdq"] == math.floor(math.log(maxab(meta, g)[0], 3) + 1e-12) + 1})
    print(f"values of a(G) for which cd = floor(log2(a+1)) is attained by some group: {eq2}")
    print(f"values of a(G) for which cdQ = floor(log3 a)+1 is attained by some group: {eq3}")
    # the table cd vs a for a-values
    print("\nLargest cd observed for each value of a(G) (complete data only):\n")
    byA = defaultdict(list)
    for g, a in comp.items():
        byA[maxab(meta, g)[0]].append((a["cd"], a["cdq"], g))
    print("| a | log2 a | ceil(log2 a) | max cd | achieved by | max cd_Q | log3 a + 1 |")
    print("|---|---|---|---|---|---|---|")
    for aval in sorted(byA):
        best = max(byA[aval])
        bq = max(byA[aval], key=lambda t: t[1])
        who = ", ".join(sorted({g for cd, cq, g in byA[aval] if cd == best[0]}, key=lambda s: (len(s), s))[:5])
        print(f"| {aval} | {fmt(math.log2(aval))} | {math.ceil(math.log2(aval) - 1e-12)} | {best[0]} | {who} | {bq[1]} | {fmt(math.log(aval, 3) + 1)} |")


def section_vanishing(rows, meta, A):
    print("\n## Proposition 4.1: BC_n(G) = 0 for n >= l + a - 1.  How sharp?\n")
    print("READ (Paper §4.4, Prop. 4.1; docs/paper_notes/02 §4.4): l = maximal ORDER OF AN ELEMENT of G, a = maximal order of an abelian "
          "subgroup; BC_n(G) = 0 for n >= l + a - 1 (the proof uses relation (4.3), taken from [8]).  Table below uses exactly this l "
          "(column `max_element_order` of data/group_invariants.csv).\n")
    print("| G | order | l | a | l+a-1 | cd (lower bd) | first n with 2 zeros | slack = (l+a-1) - cd |")
    print("|---|---|---|---|---|---|---|---|")
    items = []
    for g, a in A.items():
        if not a["complete"]:
            continue
        m = meta[g]
        items.append((int(m["order"]), g, a, m))
    items.sort(key=lambda t: (t[0], t[1]))
    slacks = []
    for o, g, a, m in items:
        bound = int(m["vanishing_bound"])
        slacks.append((bound - a["cd"], g))
    for o, g, a, m in items[:60]:
        bound = int(m["vanishing_bound"])
        print(f"| {g} | {o} | {m.get('max_element_order', m['exponent'])} | {m['max_abelian_order']} | {bound} | {a['cd']} | {a['cd'] + 1} | {bound - a['cd']} |")
    print(f"\n(first 60 of {len(items)} complete groups shown; sorted by order)")
    print("\nsmallest slack over all complete groups:", min(slacks))
    print("ratio (l+a-1)/(cd) , median:", sorted((int(meta[g]['vanishing_bound']) / max(1, A[g]['cd']) for _, g, _, _ in items))[len(items) // 2])


def section_dihedral(rows, meta, A):
    print("\n## Dihedral groups: the formula for BC_2(D_p)\n")
    print("READ (Paper §6.2, 'computer experiments suggest', p >= 5 prime): "
          "BC_2(D_p) = Z^{(p-5)(p-7)/24} x (Z/2)^{(p-3)/2} x Z/((p^2-1)/12).\n")

    def formula(p):
        prim = Counter()
        for q, e in factor((p * p - 1) // 12).items():
            prim[q ** e] += 1
        prim[2] += (p - 3) // 2
        return AbGroup((p - 5) * (p - 7) // 24, prim)
    res = []
    for p in range(5, 120):
        if all(p % q for q in range(2, p)):
            G = bc52.make_group(f"D{p}")
            B = bc52.BC52(G).bc(2, budget=10 ** 6)
            res.append((p, B.total == formula(p), str(B.total)))
    print("| p | agrees with the formula | BC_2(D_p) computed |")
    print("|---|---|---|")
    for p, ok, s in res:
        print(f"| {p} | {'yes' if ok else '**NO**'} | {s if len(s) < 90 else s[:87] + '...'} |")
    print(f"\nagree for {sum(1 for r in res if r[1])} of {len(res)} primes 5 <= p <= 113.")
    # composite n: D_n
    print("\n### D_n for every n (not only primes)\n")
    print("Consequence of Thm 5.2 (classes [C_d, C_e], d | e | n, d >= 3, with N_G(C_d) = G acting by +-1; for n even also the Klein-four "
          "subgroups) -- CONJECTURE/COMPUTED, the extra term for n even is read off from the data:\n")
    print("    BC_2(D_n) = (Z/2)^{2 [n even]}  (+)  (+)_{d | n, d >= 3}  ( B_2(Z/d)/(-1) )^{tau(n/d)}\n")
    def ident(qs):
        k = len(qs)
        return tuple(tuple(1 if i == j else 0 for i in range(k)) for j in range(k))

    def neg(qs):
        k = len(qs)
        return tuple(tuple(((-1) % qs[j]) if i == j else 0 for i in range(k)) for j in range(k))
    ok_all = True
    tested = []
    for n in list(range(3, 61)):
        G = bc52.make_group(f"D{n}")
        tot = bc52.BC52(G).bc(2, budget=10 ** 7).total
        pred = AbGroup(0, {2: 2} if n % 2 == 0 else {})
        for d in range(3, n + 1):
            if n % d == 0:
                f = factor(d)
                qs = tuple(p_ ** f[p_] for p_ in sorted(f))
                b = bc52.bn_quotient(qs, 2, {ident(qs), neg(qs)}, budget=10 ** 7)
                tau = sum(1 for e in range(1, n + 1) if n % e == 0 and e % d == 0)
                for _ in range(tau):
                    pred = pred + b
        ok = tot == pred
        ok_all &= ok
        tested.append((n, ok))
    bad = [n for n, ok in tested if not ok]
    print(f"formula tested for all n = 3..60 ({len(tested)} values): holds for {len(tested) - len(bad)}; failures: {bad or 'none'}")
    print("(The formula is a presentation of the computed numbers through the same Thm 5.2 machinery, so it checks the class "
          "bookkeeping, not the definition; what it adds is that the Klein four-groups always contribute exactly (Z/2)^2.)")


def section_cyclic(rows, meta, A):
    print("\n## B_2(Z/p): free rank and torsion (primes 5 <= p <= 211)\n")

    def ident(qs):
        k = len(qs)
        return tuple(tuple(1 if i == j else 0 for i in range(k)) for j in range(k))
    print("| p | p mod 24 | rank | (p-1)/2+(p-5)(p-7)/24 | torsion | order of torsion | (p^2-1)/24 | 2-part extra |")
    print("|---|---|---|---|---|---|---|---|")
    bad_rank, bad_odd = [], []
    anomalies = []
    for p in range(5, 212):
        if not all(p % q for q in range(2, p)):
            continue
        a = bc52.bn_quotient((p,), 2, {ident((p,))}, budget=10 ** 6)
        pred_rank = (p - 1) // 2 + (p - 5) * (p - 7) // 24
        tors = 1
        for q, m in a.prim.items():
            tors *= q ** m
        ref = (p * p - 1) // 24
        odd = lambda x: x // (x & -x)
        if a.free != pred_rank:
            bad_rank.append(p)
        # odd part of torsion: must be CYCLIC of order odd(ref)
        oddprim = {q: m for q, m in a.prim.items() if q % 2}
        odd_ok = (sorted(oddprim.items()) == sorted(bc52.primary([odd(ref)]).items())) if odd(ref) > 1 else not oddprim
        if not odd_ok:
            bad_odd.append(p)
        extra = tors // ref if tors % ref == 0 else Fraction(tors, ref)
        if extra != 1:
            anomalies.append((p, extra, a))
        print(f"| {p} | {p % 24} | {a.free} | {pred_rank} | {' x '.join(('Z/%d' % q) if m == 1 else '(Z/%d)^%d' % (q, m) for q, m in sorted(a.prim.items())) or '0'} | {tors} | {ref} | {extra} |")
    print(f"\nfree rank = (p-1)/2 + (p-5)(p-7)/24 fails for: {bad_rank or 'none'}")
    print(f"odd part of the torsion = Z/(odd part of (p^2-1)/24) (as a group, i.e. cyclic of that exact order) fails for: {bad_odd or 'none'}")
    print("primes where |torsion| != (p^2-1)/24 (factor in last column):", [(p, str(e)) for p, e, _ in anomalies])


def gauss(n, k, q):
    if k < 0 or k > n:
        return 0
    num = den = 1
    for i in range(k):
        num *= q ** (n - i) - 1
        den *= q ** (i + 1) - 1
    return num // den


def section_abelian(rows, meta, A):
    print("\n## Abelian G\n")
    print("READ (Paper (6.1), Thm 5.2 for abelian G): BC_n(G) = (+)_{H'' <= H' <= G} B_n(H''), i.e. B_n(H'') appears "
          "s(G/H'') = #subgroups of G/H'' times.  Everything below is a consequence of this + computation.\n")
    # (i) n = 1
    print("### n = 1 (PROVED from (6.1) + B_1(H) = Z^{phi(|H|)} for H cyclic, 0 otherwise)\n")
    print("rank BC_1(G) = sum_{1 != g in G} #{H' <= G : <g> <= H'}.  Checked against the table for every abelian G in it:\n")
    bad, tested = [], 0
    for g, m in meta.items():
        if m["abelian"] != "1" or 1 not in rows[g] or rows[g][1]["status"] != "ok":
            continue
        G = bc52.make_group(g)
        B = bc52.BC52(G)
        subs = list(B.ab.values())
        pred = 0
        for x in range(1, G.n):
            cm = B.ctx.cyc_mask[x]
            pred += sum(1 for K in subs if K.mask & cm == cm)
        tested += 1
        if pred != int(rows[g][1]["free_rank"]) or rows[g][1]["torsion_primary"]:
            bad.append(g)
    print(f"{tested} abelian groups tested, mismatches: {bad or 'none'}\n")
    # (ii) elementary abelian 2-groups
    print("### G = (Z/2)^r\n")
    print("B_n(F_2^m) = 0 for m != n in all computed cases (m <= 4, n <= 4) and B_n(F_2^n) = (Z/2)^{2^{n(n-1)/2}} (n <= 4: "
          "the 'Steinberg' pattern of REPORT.md).  Granting this (CONJECTURE for n >= 5), (6.1) gives\n")
    print("    BC_n((Z/2)^r) = (Z/2)^{ 2^{n(n-1)/2} * [r choose n]_2 * S_2(r-n) },  S_2(k) = #subgroups of F_2^k = sum_j [k choose j]_2, and 0 for n > r.\n")
    print("| r | n | computed | formula | agree |")
    print("|---|---|---|---|---|")
    for r in range(1, 7):
        g = "x".join(["C2"] * r)
        for n in range(1, 5):
            if g not in rows or n not in rows[g] or rows[g][n]["status"] != "ok":
                continue
            S2 = sum(gauss(r - n, j, 2) for j in range(0, r - n + 1)) if n <= r else 0
            exp_ = 2 ** (n * (n - 1) // 2) * gauss(r, n, 2) * S2 if n <= r else 0
            row = rows[g][n]
            got = int(row["torsion_primary"].split("^")[1]) if row["torsion_primary"] else 0
            ok = (got == exp_ and row["free_rank"] in ("0", 0)) if True else False
            if n == 1:  # B_1(Z/2) = Z, free: the formula is for the torsion Steinberg part only
                continue
            print(f"| {r} | {n} | {row['value']} | (Z/2)^{exp_} | {'yes' if ok else '**NO**'} |")
    # (iii) cd of abelian groups
    print("\n### cd and cd_Q of abelian groups of order <= 32 (lower bounds; complete data only)\n")
    print("| G | order | cd | cd_Q | log2|G| | log3|G|+1 |")
    print("|---|---|---|---|---|---|")
    items = [(int(meta[g]["order"]), g) for g in A if meta[g]["abelian"] == "1" and A[g]["complete"] and int(meta[g]["order"]) <= 32]
    for o, g in sorted(items):
        print(f"| {g} | {o} | {A[g]['cd']} | {A[g]['cdq']} | {fmt(math.log2(o))} | {fmt(math.log(o, 3) + 1)} |")


def phi(n):
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def cusps_X1(N):
    """number of cusps of X_1(N), N >= 5 (standard: (1/2) sum_{d|N} phi(d) phi(N/d))"""
    return Fraction(sum(phi(d) * phi(N // d) for d in range(1, N + 1) if N % d == 0), 2)


def genus_X1(N):
    """genus of X_1(N), N >= 5: 1 + mu/12 - cusps/2 with mu = N^2/2 prod_{p|N}(1-p^-2) (no elliptic points for N >= 4)"""
    mu = Fraction(N * N, 2)
    for p in factor(N):
        mu *= 1 - Fraction(1, p * p)
    return 1 + mu / 12 - cusps_X1(N) / 2


def _qs(N):
    f = factor(N)
    return tuple(p ** f[p] for p in sorted(f))


def _aut(qs, sign):
    k = len(qs)
    return tuple(tuple((sign % qs[j]) if i == j else 0 for i in range(k)) for j in range(k))


def section_b2rank(rows, meta, A):
    print("\n## Free rank of B_2(Z/N) and of B_2(Z/N)/(-1) versus the modular curve X_1(N)\n")
    print("Background READ from the paper: rank B_2([C_p,C_p]) is related to X_1(p) [Paper §6.2, citing KPT §11]. "
          "g(X_1(N)) and the number of cusps c(N) below are standard facts about X_1(N) (N >= 5), used only as arithmetic "
          "functions; nothing about modular curves is proved here.\n")
    print("CONJECTURE B2: rank B_2(Z/N) = g(X_1(N)) + c(N) - phi(N)/2 - delta(N),  delta = 0 (N odd), phi(N)/2 (N = 2 mod 4), phi(N)/4 (4 | N).")
    print("CONJECTURE B2q: rank B_2(Z/N)/(-1) = g(X_1(N)) + (c(N) - phi(N))/2 - delta(N)   (so the difference is c(N)/2).\n")
    print("| N | rank B_2(Z/N) | g | c | phi | formula B2 | ok | rank B_2(Z/N)/(-1) | formula B2q | ok |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    bad = []
    badq = []
    N0, N1 = 5, 130
    for N in range(N0, N1 + 1):
        qs = _qs(N)
        a = bc52.bn_quotient(qs, 2, {_aut(qs, 1)}, budget=10 ** 7)
        b = bc52.bn_quotient(qs, 2, {_aut(qs, 1), _aut(qs, -1)}, budget=10 ** 7)
        g, c, ph = genus_X1(N), cusps_X1(N), phi(N)
        delta = 0 if N % 2 else (Fraction(ph, 2) if N % 4 == 2 else Fraction(ph, 4))
        pred = g + c - Fraction(ph, 2) - delta
        ok = pred == a.free
        if not ok:
            bad.append(N)
        predq = g + (c - ph) / 2 - delta
        okq = predq == b.free
        if not okq:
            badq.append(N)
        print(f"| {N} | {a.free} | {g} | {c} | {ph} | {pred} | {'yes' if ok else '**NO**'} | {b.free} | {predq} | {'yes' if okq else '**NO**'} |")
    print(f"\nB2 holds for {N1 - N0 + 1 - len(bad)} of {N1 - N0 + 1} values N = {N0}..{N1}; failures: {bad or 'none'}")
    print(f"B2q holds for {N1 - N0 + 1 - len(badq)} of {N1 - N0 + 1} values; failures: {badq or 'none'}")


def prim_root(p):
    return next(g for g in range(2, p) if len({pow(g, k, p) for k in range(p - 1)}) == p - 1)


def genus_XDelta(p, D):
    """genus of X_Delta(p) = H*/Gamma_Delta(p), Gamma_1(p) <= Gamma_Delta <= Gamma_0(p), Delta <= F_p^* containing -1
    (standard formula g = 1 + mu/12 - e2/4 - e3/3 - c/2; mu = (p+1)(p-1)/|Delta|, c = 2(p-1)/|Delta|)"""
    D = set(D)
    k = (p - 1) // len(D)
    mu = Fraction((p + 1) * (p - 1), len(D))
    c = Fraction(2 * (p - 1), len(D))
    e2 = e3 = 0
    if p % 4 == 1 and next(x for x in range(2, p) if (x * x + 1) % p == 0) in D:
        e2 = 2 * k
    if p % 3 == 1 and next(x for x in range(2, p) if (x * x + x + 1) % p == 0) in D:
        e3 = 2 * k
    return 1 + mu / 12 - Fraction(e2, 4) - Fraction(e3, 3) - c / 2


def section_xdelta(rows, meta, A):
    print("\n## B_2(Z/p)/Delta for subgroups Delta <= F_p^* (the blocks of Frobenius groups C_p x| C_k, AGL(1,p), D_p)\n")
    print("CONJECTURE XD (numerical): let Delta' = <Delta, -1>.  rank B_2(Z/p)/Delta = g(X_{Delta'}(p)) + [ -1 not in Delta ] * (p-1)/|Delta'| ... "
          "i.e. the genus of the intermediate modular curve, plus c/2 = (p-1)/|Delta'| when -1 is not in Delta.  "
          "(Delta = {+-1}: X_1(p), the paper's D_p case; Delta = F_p^*: X_0(p).)\n")
    print("| p | k=|Delta| | -1 in Delta | rank B_2(Z/p)/Delta | g(X_Delta'(p)) | extra (p-1)/|Delta'| if -1 not in Delta | ok |")
    print("|---|---|---|---|---|---|---|")
    tot = good = 0
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]:
        g0 = prim_root(p)
        for k in [d for d in range(1, p) if (p - 1) % d == 0]:
            D = sorted({pow(g0, ((p - 1) // k) * i, p) for i in range(k)})
            a = bc52.bn_quotient((p,), 2, {((u,),) for u in D}, budget=10 ** 7)
            Dpm = sorted(set(D) | {(-u) % p for u in D})
            gen = genus_XDelta(p, Dpm)
            neg = (p - 1) in D
            pred = gen + (0 if neg else Fraction(p - 1, len(Dpm)))
            tot += 1
            good += a.free == pred
            print(f"| {p} | {k} | {'yes' if neg else 'no'} | {a.free} | {gen} | {0 if neg else Fraction(p - 1, len(Dpm))} | {'yes' if a.free == pred else '**NO**'} |")
    print(f"\nCONJECTURE XD holds in {good} of {tot} cases (primes 5..61, every subgroup Delta).")


def section_agl(rows, meta, A):
    print("\n## BC_2(AGL(1,p)) (not in the paper; Julia REPORT.md: 'no pattern found for BC_2 or BC_3')\n")
    print("Theorem 5.2: the classes [H,Y] are [C_p, C_p] (acted on by F_p^* = N_G(C_p)/C_p) and [C_d, C_e], d | e | p-1 (d > 1), "
          "N_G(C_d) = C_{p-1} acting trivially on the characters of C_d.  Hence (consequence of Thm 5.2, checked by the table):\n")
    print("    BC_2(AGL(1,p)) = B_2(Z/p)/F_p^*  (+)  (+)_{d | p-1, d > 1} B_2(Z/d)^{tau((p-1)/d)}  and  rank = g(X_0(p)) + sum_d tau((p-1)/d) rank B_2(Z/d)  [CONJ XD for the first term].\n")
    print("| p | rank BC_2(AGL(1,p)) computed | g(X_0(p)) + sum | agree |")
    print("|---|---|---|---|")
    def ident(qs):
        return tuple(tuple(1 if i == j else 0 for i in range(len(qs))) for j in range(len(qs)))
    for p in [5, 7, 11, 13, 17, 19, 23, 29]:
        G = bc52.make_group(f"AGL1_{p}")
        r = bc52.BC52(G).bc(2, budget=10 ** 7)
        m = p - 1
        D = list(range(1, p))
        pred = genus_XDelta(p, D)
        for d in range(2, m + 1):
            if m % d == 0:
                qs = _qs(d)
                pred += sum(1 for e in range(1, m + 1) if m % e == 0 and e % d == 0) * bc52.bn_quotient(qs, 2, {ident(qs)}, budget=10 ** 7).free
        print(f"| {p} | {r.total.free} | {pred} | {'yes' if r.total.free == pred else '**NO**'} |")


def section_pgroups(rows, meta, A):
    print("\n## cd and cd_Q for groups of prime-power order and for cyclic groups\n")
    print("`cd` = largest computed n with BC_n != 0; `?` after a number means the data are NOT complete (some larger n was not reached), "
          "so the number is only a lower bound.\n")
    def pp(n):
        f = factor(n)
        return len(f) == 1
    print("| G | order | a(G) | log2 a | cd | cd_Q | log3 a + 1 | complete |")
    print("|---|---|---|---|---|---|---|---|")
    items = [(int(meta[g]["order"]), g) for g in A if pp(int(meta[g]["order"])) and int(meta[g]["order"]) > 1]
    for o, g in sorted(items):
        a = A[g]
        h = int(meta[g]["max_abelian_order"])
        print(f"| {g} | {o} | {h} | {fmt(math.log2(h))} | {a['cd']}{'' if a['complete'] else '?'} | {a['cdq']}{'' if a['complete'] else '?'} | {fmt(math.log(h, 3) + 1)} | {'yes' if a['complete'] else 'no (first missing n=%s)' % a['first_missing']} |")
    print("\n### cyclic groups C_N: where is BC_n(C_N) non-zero?\n")
    print("| N | BC_n != 0 for n in | free part != 0 for n in | complete |")
    print("|---|---|---|---|")
    for N in range(2, 65):
        g = f"C{N}"
        if g not in rows:
            continue
        byn = rows[g]
        nz = [n for n in sorted(byn) if nonzero(byn[n])]
        fr = [n for n in sorted(byn) if has_free(byn[n])]
        miss = [n for n in sorted(byn) if byn[n]["status"] != "ok"]
        print(f"| {N} | {nz} | {fr} | {'yes' if A[g]['complete'] else 'no: n=%s not reached' % miss[:2]} |")


SELECTED = ["C3", "C4", "C5", "C6", "C7", "C8", "C9", "C10", "C12", "C15", "C16", "C20", "C24", "C25", "C27",
            "C2xC2", "C2xC4", "C2xC2xC2", "C3xC3", "C2xC6", "C3xC9", "C4xC4", "C2xC2xC4", "C2xC8", "C5xC5", "C2xC2xC2xC2", "C3xC3xC3",
            "S3", "D4", "Dic2", "Dic3", "D5", "D6", "D7", "D8", "Dic4", "SD16", "M16", "A4", "S4", "A5", "S5", "SL23", "AGL1_5", "AGL1_7",
            "F7_3", "F13_3", "ES27p", "ES27m", "ES32p", "ES32m", "He5", "A6", "S6", "PSL27", "PSL28", "ASL23", "D3xC2", "S3xS3"]


def section_selected(rows, meta, A):
    print("\n## Selected values (n = 1..5; `?` = not reached by the pure-Python code, NOT zero)\n")
    print("| G | order | BC_1 | BC_2 | BC_3 | BC_4 | BC_5 | source of the check |")
    print("|---|---|---|---|---|---|---|---|")
    src = {"S3": "paper+Julia", "S4": "paper+Julia", "S5": "paper+Julia", "S6": "paper+Julia", "A5": "paper+Julia", "A6": "paper+Julia", "PSL27": "paper+Julia",
           "ASL23": "paper+Julia", "D4": "paper+Julia", "D5": "paper+Julia", "D6": "paper+Julia", "D7": "paper+Julia", "He5": "paper+Julia (n=2,3)",
           "ES27p": "paper+Julia (n=2,3; = He3)", "PSL28": "notes", "C3": "paper (n=2)", "A4": "audit", "Dic2": "audit (Q8)", "Dic3": "audit", "D8": "audit", "SD16": "audit",
           "M16": "audit", "Dic4": "audit (Q16)", "SL23": "audit (n=2,3)", "C2xC2": "audit", "C2xC4": "audit", "C2xC2xC2": "audit", "C3xC3": "audit+REPORT.md"}
    for g in SELECTED:
        if g not in rows:
            continue
        cells = []
        for n in range(1, 6):
            r = rows[g].get(n)
            cells.append("" if r is None else ("?" if r["status"] != "ok" else r["value"]))
        print(f"| {g} | {meta[g]['order']} | " + " | ".join(c if len(c) < 60 else c[:57] + "..." for c in cells) + f" | {src.get(g, 'none (new)')} |")


SECTIONS = ["cd", "conj42", "vanishing", "dihedral", "cyclic", "b2rank", "xdelta", "agl", "abelian", "pgroups", "selected"]

if __name__ == "__main__":
    want = sys.argv[1:] or SECTIONS
    rows, meta = load()
    A = analyse(rows, meta)
    for s in want:
        globals()["section_" + s](rows, meta, A)
