"""Character-theoretic certificate for B_2(F_3^2) (x) Q  as a GL_2(F_3)-module.  Exact rational arithmetic only.

Everything is computed from group data; NO character table is looked up:
  chi_M(g)   = trace of g on M (x) Q  (QuotientModule with l = None; the quotient of Q^N by the Q-span of the relations)
  pi(g)      = number of lines of F_q^2 fixed by g  (permutation character of G on G/B)
  alpha      = a character F_q^x -> {+-1} (alpha = sign for q = 3);  lin_a(g) = alpha(det g)
  psi1       = lin_a * (pi - 1)                       ("twisted Steinberg", degree q)
  psi2(g)    = (1/|B|) sum_{x in G, x^-1 g x in B} alpha(d'),  d' = lower-right entry of x^-1 g x  (Ind_B^G(1 (x) alpha), degree q+1)
Facts about complex characters of a finite group used (textbook, not re-proved here): orthogonality of irreducible
characters, a genuine character of norm <chi,chi> = 1 is irreducible, a representation is determined up to isomorphism by its
character (Maschke), Frobenius reciprocity / the induced character formula.
"""
from fractions import Fraction
from . import bn as bnmod, modules


def gl2_elements(q):
    return [((a, b), (c, d)) for a in range(q) for b in range(q) for c in range(q) for d in range(q) if (a * d - b * c) % q]


def det(g, q):
    return (g[0][0] * g[1][1] - g[0][1] * g[1][0]) % q


def conj_classes(G, q):
    inv = {g: bnmod.mat_inv(g, q) for g in G}
    seen, classes = set(), []
    for g in G:
        if g in seen:
            continue
        cl = {bnmod.mat_mul(bnmod.mat_mul(x, g, q), inv[x], q) for x in G}
        seen |= cl
        classes.append(sorted(cl))
    return classes


def fixed_lines(g, q):
    n = 0
    for v in [(1, t) for t in range(q)] + [(0, 1)]:
        w = tuple(sum(g[i][k] * v[k] for k in range(2)) % q for i in range(2))
        # w proportional to v?
        if (w[0] * v[1] - w[1] * v[0]) % q == 0:
            n += 1
    return n


def legendre_sign(a, q):
    """the quadratic character of F_q^x (q odd prime)."""
    return 1 if pow(a, (q - 1) // 2, q) == 1 else -1


def inner(f, h, G):
    return Fraction(sum(f[g] * h[g] for g in G), len(G))     # all our characters are real-valued


def build(q=3, alpha=legendre_sign):
    p = q
    G = gl2_elements(q)
    inv = {g: bnmod.mat_inv(g, q) for g in G}
    B = [g for g in G if g[1][0] == 0]
    # psi_B(b) = alpha(b_22) must be a homomorphism B -> {+-1}
    for b in B:
        for c in B:
            assert alpha(bnmod.mat_mul(b, c, q)[1][1], q) == alpha(b[1][1], q) * alpha(c[1][1], q), "psi_B not multiplicative"
    bn = bnmod.BN(p, 2, 2)
    Q = modules.QuotientModule(bn, None)
    chi_M = {}
    for g in G:
        rho = Q.rho(g)
        tr = sum(rho[i][i] for i in range(Q.d))
        chi_M[g] = tr
    lin = {g: alpha(det(g, q), q) for g in G}
    pi = {g: fixed_lines(g, q) for g in G}
    psi1 = {g: lin[g] * (pi[g] - 1) for g in G}
    psi2 = {}
    for g in G:
        s = Fraction(0)
        for x in G:
            y = bnmod.mat_mul(bnmod.mat_mul(inv[x], g, q), x, q)
            if y[1][0] == 0:
                s += alpha(y[1][1], q)
        psi2[g] = s / len(B)
    return dict(G=G, Q=Q, chi_M=chi_M, lin=lin, pi=pi, psi1=psi1, psi2=psi2, B=B)


def verify(q=3, alpha=legendre_sign):
    D = build(q, alpha)
    G = D["G"]
    classes = conj_classes(G, q)
    res = {}
    # chi_M, psi1, psi2 are class functions
    for name in ("chi_M", "psi1", "psi2"):
        for cl in classes:
            assert len({D[name][g] for g in cl}) == 1, f"{name} is not a class function"
    assert all(D["psi2"][g].denominator == 1 for g in G)
    one = D["lin"]
    # lin_a = alpha(det) is a linear character; psi1 + lin_a = lin_a * pi = Ind_B^G(lin_a|_B): a genuine character containing lin_a once
    n_lin = inner({g: one[g] * D["pi"][g] for g in G}, one, G)
    res["<lin*pi, lin>"] = n_lin
    res["<psi1,psi1>"] = inner(D["psi1"], D["psi1"], G)
    res["<psi2,psi2>"] = inner(D["psi2"], D["psi2"], G)
    res["<psi1,psi2>"] = inner(D["psi1"], D["psi2"], G)
    res["deg psi1"] = D["psi1"][next(g for g in G if g == ((1, 0), (0, 1)))]
    res["deg psi2"] = D["psi2"][((1, 0), (0, 1))]
    res["dim M(x)Q"] = D["Q"].d
    res["chi_M == psi1+psi2 on all of G"] = all(D["chi_M"][g] == D["psi1"][g] + D["psi2"][g] for g in G)
    res["<chi_M,chi_M>"] = inner(D["chi_M"], D["chi_M"], G)
    res["classes"] = [(len(cl), D["chi_M"][cl[0]], D["psi1"][cl[0]], D["psi2"][cl[0]]) for cl in classes]
    return res, D


if __name__ == "__main__":
    for name, al in [("alpha = sign (q=3)", legendre_sign), ("alpha = trivial", lambda a, q: 1)]:
        r, _ = verify(3, al)
        print("==", name)
        for k, v in r.items():
            print(k, v)
