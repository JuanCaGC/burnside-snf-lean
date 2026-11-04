"""Steinberg certificate for p = l = 2 (and any (p, r, l=p) in principle):

   certSt p r n l j          (j = twist exponent, default 0: the module is compared with St_l (x) det^j)
   gens K ; K lines "gen ..."
   dim d
   Phi : d lines of d entries   (an F_l-linear isomorphism  M (x) F_l -> St_l  intertwining the generators)
   u   : d entries              (a vector of M (x) F_l whose orbit under the upper unitriangular Sylow U spans)

Checker: recompute rho_i (module M (x) F_l from bn.py) and sigma_i (St_l (x) det^j from steinberg.py, det(g) read in F_p^x
inside F_l); verify  d = p^{r(r-1)/2},
Phi invertible, sigma_i Phi = Phi rho_i for all generators (which generate GL_r(F_p)); U = <E_{i,i+1}(1)> has order
p^{r(r-1)/2}, consists of upper unitriangular matrices, and {rho_x u : x in U} spans M (x) F_l, so M|_U is the regular module.
"""
import random
from . import bn as bnmod, fplin, modules, steinberg, produce, slp as slpmod


def unitriangular_generators(p, r):
    gens = []
    for i in range(r - 1):
        m = [list(row) for row in bnmod.identity(r)]
        m[i][i + 1] = 1
        gens.append(tuple(tuple(x) for x in m))
    return gens


def sylow_elements(p, r):
    """all elements of U = <E_{i,i+1}(1)> as matrices, by BFS; asserts they are unitriangular."""
    U = bnmod.gl_closure(unitriangular_generators(p, r), p, r)
    for m in U:
        assert all(m[i][i] == 1 for i in range(r)) and all(m[i][j] == 0 for i in range(r) for j in range(i)), "not unitriangular"
    return U


def find_phi(M_mats, St_mats, d, l, rng, tries=500):
    for _ in range(tries):
        a, prog = produce.random_element(M_mats, d, l, rng)
        N = fplin.nullspace(a, l)
        if len(N) != 1:
            continue
        a2 = slpmod.evaluate(prog, St_mats, d, l)
        N2 = fplin.nullspace(a2, l)
        if len(N2) != 1:
            continue
        v, v2 = N[0], N2[0]
        S = fplin.Span(2 * d, l)
        pairs = []
        S.add(v + v2)
        pairs.append((v, v2))
        queue = [(v, v2)]
        ok = True
        while queue and ok:
            m, s = queue.pop()
            for Mm, Ss in zip(M_mats, St_mats):
                m2, s2 = fplin.mat_vec(Mm, m, l), fplin.mat_vec(Ss, s, l)
                red = S.reduce(m2 + s2)
                if all(x == 0 for x in red[:d]):
                    if any(x != 0 for x in red[d:]):
                        ok = False
                        break
                    continue
                S.add(m2 + s2)
                pairs.append((m2, s2))
                queue.append((m2, s2))
        if not ok or len(pairs) < d:
            continue
        Mmat = fplin.transpose([m for m, _ in pairs])
        Smat = fplin.transpose([s for _, s in pairs])
        Phi = fplin.mat_mul(Smat, fplin.mat_inverse(Mmat, l), l)
        if all(fplin.mat_mul(Ss, Phi, l) == fplin.mat_mul(Phi, Mm, l) for Mm, Ss in zip(M_mats, St_mats)):
            return Phi
    raise RuntimeError("no intertwiner found")


def find_regular_vector(mats_by_elem, d, l, rng, tries=2000):
    """a vector u with {x u : x in U} spanning F^d (d = |U|)."""
    for _ in range(tries):
        u = [rng.randrange(l) for _ in range(d)]
        S = fplin.Span(d, l)
        for X in mats_by_elem:
            S.add(fplin.mat_vec(X, u, l))
        if S.dim == d:
            return u
    raise RuntimeError("no regular vector found")


def sylow_module_matrices(rho_gens, gens, p, r, l):
    """rho_x for every x in U, by BFS over words in the transvections (whose rho we have among rho_gens or compute)."""
    raise NotImplementedError


def det_mod(g, p):
    """determinant of an r x r matrix over F_p (Laplace expansion; r is tiny)."""
    r = len(g)
    if r == 1:
        return g[0][0] % p
    return sum((-1) ** j * g[0][j] * det_mod(tuple(tuple(row[:j] + row[j + 1:]) for row in g[1:]), p) for j in range(r)) % p


def twisted(St, gens, p, l, j):
    return [fplin.mat_scale(pow(det_mod(g, p), j, l), s_, l) for g, s_ in zip(gens, St.sigma)]


def build(p, r, n, l, gens, rng, twist=0):
    bn = bnmod.BN(p, r, n)
    Q = modules.QuotientModule(bn, l)
    # rho for the generators of GL and for the unitriangular generators
    mats = [Q.rho(g) for g in gens]
    St = steinberg.SteinbergModule(p, r, l, gens)
    assert St.d == Q.d == p ** (r * (r - 1) // 2), (St.d, Q.d)
    Phi = find_phi(mats, twisted(St, gens, p, l, twist), Q.d, l, rng)
    Ugens = unitriangular_generators(p, r)
    Urho = {g: Q.rho(g) for g in Ugens}
    elems = {bnmod.identity(r): fplin.identity(Q.d)}
    todo = [bnmod.identity(r)]
    while todo:
        x = todo.pop()
        for g in Ugens:
            y = bnmod.mat_mul(x, g, p)
            if y not in elems:
                elems[y] = fplin.mat_mul(elems[x], Urho[g], l)
                todo.append(y)
    u = find_regular_vector(list(elems.values()), Q.d, l, rng)
    return dict(p=p, r=r, n=n, l=l, gens=gens, d=Q.d, Phi=Phi, u=u, twist=twist)


def dumps(c):
    out = [f"certSt {c['p']} {c['r']} {c['n']} {c['l']} {c.get('twist', 0)}", f"gens {len(c['gens'])}"]
    for g in c["gens"]:
        out.append("gen " + " ".join(str(x) for row in g for x in row))
    out.append(f"dim {c['d']}")
    out.append("Phi")
    for row in c["Phi"]:
        out.append(" ".join(map(str, row)))
    out.append("u " + " ".join(map(str, c["u"])))
    return "\n".join(out) + "\n"


def check(text):
    lines = iter(text.strip().split("\n"))
    head = next(lines).split()
    assert head[0] == "certSt"
    p, r, n, l = map(int, head[1:5])
    twist = int(head[5]) if len(head) > 5 else 0
    assert l == p, "this checker is for the defining characteristic l = p"
    K = int(next(lines).split()[1])
    gens = []
    for _ in range(K):
        vals = list(map(int, next(lines).split()[1:]))
        gens.append(tuple(tuple(vals[i * r:(i + 1) * r]) for i in range(r)))
    assert len(bnmod.gl_closure(gens, p, r)) == bnmod.gl_order(p, r), "gens do not generate GL_r(F_p)"
    d = int(next(lines).split()[1])
    assert next(lines).strip() == "Phi"
    Phi = [list(map(int, next(lines).split())) for _ in range(d)]
    u = list(map(int, next(lines).split()[1:]))
    Npos = r * (r - 1) // 2
    bn = bnmod.BN(p, r, n)
    Q = modules.QuotientModule(bn, l)
    assert Q.d == d == p ** Npos, f"dimensions: M(x)F_l has {Q.d}, certificate {d}, p^N = {p ** Npos}"
    mats = [Q.rho(g) for g in gens]
    St = steinberg.SteinbergModule(p, r, l, gens)
    assert St.d == d, "St has the wrong dimension"
    fplin.mat_inverse(Phi, l)                                    # Phi invertible
    for Mm, Ss in zip(mats, twisted(St, gens, p, l, twist)):
        assert fplin.mat_mul(Ss, Phi, l) == fplin.mat_mul(Phi, Mm, l), "Phi does not intertwine"
    # restriction to the Sylow p-subgroup U of upper unitriangular matrices is the regular module
    U = sylow_elements(p, r)
    assert len(U) == p ** Npos, "|U| != p^N"
    S = fplin.Span(d, l)
    for x in U:
        S.add(fplin.mat_vec(Q.rho(x), u, l))
    assert S.dim == d, "the U-orbit of u does not span M (x) F_l"
    return dict(p=p, r=r, n=n, twist=twist, dim=d, U_order=len(U))
