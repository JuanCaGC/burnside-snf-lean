"""Certificate A: the action of GL_r(F_p) on the symbols preserves the relation lattice.

For every generator g of GL_r(F_p) and for g^{-1}: an integer matrix X_g with   R P_g = X_g R   (R = relation matrix of
bn.py, P_g = permutation matrix of the action on symbols, e_beta P_g = e_{g.beta}).  Because the relation set of bn.py is
defined g-equivariantly, X_g turns out to be a PERMUTATION of the relation rows; the certificate stores that
permutation `pi_g` (row i of R, moved by P_g, is row pi_g[i] of R).  The checker below accepts any X_g given as sparse
integer rows ((row index, coefficient) lists), so the format is general.

Text format (one certificate per file):
    certA p r n
    gens K
    gen <r*r entries row-major>
    X <N_rows> then N_rows lines "k i1 c1 i2 c2 ..."   (row t of X_g: sum_j c_j * (row i_j of R))
    ... (the same two lines for g^{-1}) ...
"""
from . import bn as bnmod


def sparse_perm_apply(row, sigma):
    """row (tuple of (col, coef)) times P_g : column c goes to sigma[c]."""
    return tuple(sorted((sigma[c], v) for c, v in row))


def produce(bn, gens):
    p, r = bn.p, bn.r
    rows = bn.relation_rows()
    index = {row: i for i, row in enumerate(rows)}
    entries = []
    for g in gens:
        for gg in (g, bnmod.mat_inv(g, p)):
            sigma = bn.symbol_perm(gg)
            X = []
            for row in rows:
                moved = sparse_perm_apply(row, sigma)
                if moved not in index:
                    raise RuntimeError("relation lattice not preserved by a permutation of rows -- need a general X_g")
                X.append(((index[moved], 1),))
            entries.append((gg, X))
    return entries


def dumps(bn, entries):
    out = [f"certA {bn.p} {bn.r} {bn.n}", f"entries {len(entries)}"]
    for g, X in entries:
        out.append("gen " + " ".join(str(x) for row in g for x in row))
        out.append(f"X {len(X)}")
        for terms in X:
            out.append(str(len(terms)) + "".join(f" {i} {c}" for i, c in terms))
    return "\n".join(out) + "\n"


def check(text):
    """returns a dict of facts; raises AssertionError if anything fails.  Uses only bn.py (the statement) and this file."""
    lines = iter(text.strip().split("\n"))
    tag, p, r, n = next(lines).split()
    assert tag == "certA"
    p, r, n = int(p), int(r), int(n)
    bn = bnmod.BN(p, r, n)
    rows = bn.relation_rows()
    N = bn.N
    nent = int(next(lines).split()[1])
    seen_gens = []
    for _ in range(nent):
        parts = next(lines).split()
        assert parts[0] == "gen"
        vals = list(map(int, parts[1:]))
        g = tuple(tuple(vals[i * r:(i + 1) * r]) for i in range(r))
        assert bnmod.rank_mod_p(g, p, r) == r, "generator not invertible"   # invertibility over F_p
        k = int(next(lines).split()[1])
        assert k == len(rows)
        X = []
        for _ in range(k):
            t = list(map(int, next(lines).split()))
            X.append([(t[1 + 2 * j], t[2 + 2 * j]) for j in range(t[0])])
        sigma = bn.symbol_perm(g)
        assert sorted(sigma) == list(range(N)), "not a permutation of symbols"
        # R P_g == X R  (compare row by row, exactly over Z)
        for t, row in enumerate(rows):
            lhs = {}
            for c, v in row:
                lhs[sigma[c]] = lhs.get(sigma[c], 0) + v
            rhs = {}
            for i, coef in X[t]:
                assert 0 <= i < len(rows), "row index out of range"
                for c, v in rows[i]:
                    rhs[c] = rhs.get(c, 0) + coef * v
            lhs = {c: v for c, v in lhs.items() if v}
            rhs = {c: v for c, v in rhs.items() if v}
            assert lhs == rhs, f"R P_g != X R at row {t}"
        seen_gens.append(g)
    # generation: the matrices (including inverses) generate GL_r(F_p)
    group = bnmod.gl_closure(seen_gens, p, r)
    assert len(group) == bnmod.gl_order(p, r), "the matrices do not generate GL_r(F_p)"
    # every generator appears together with its inverse
    S = set(seen_gens)
    assert all(bnmod.mat_inv(g, p) in S for g in seen_gens), "inverse missing"
    return dict(p=p, r=r, n=n, symbols=N, relations=len(rows), generators=len(seen_gens), group_order=len(group))
