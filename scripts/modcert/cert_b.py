"""Certificate B: composition series of M (x) F_l with Norton irreducibility certificates for every factor.

File format (text):
    certB p r n l
    gens K ; K lines "gen <r*r entries>"
    dim d
    sizes k s_1 ... s_k
    T  : d lines of d entries (columns = adapted basis; first s_1 columns span U_1, first s_1+s_2 span U_2, ...)
    for each factor j with s_j > 1:
       factor j
       prog m ; m lines (see slp.py)
       v  s_j entries
       w  s_j entries
The checker recomputes rho_i (the action of the generators on M (x) F_l) from bn.py, checks that the generators generate
GL_r(F_p), that T is invertible, that  T^{-1} rho_i T  is block upper triangular for the given block sizes (equivalently
rho_i B_j = B_j X_{i,j} for the nested bases B_j = first s_1+..+s_j columns of T), and Norton's criterion on every
diagonal block.
"""
from . import bn as bnmod, fplin, modules, norton, slp as slpmod, produce


def build(p, r, n, l, gens, rng):
    bn = bnmod.BN(p, r, n)
    Q = modules.QuotientModule(bn, l)
    mats = [Q.rho(g) for g in gens]
    T, sizes = produce.composition_series(mats, Q.d, l, rng)
    blocks = produce.diagonal_blocks(mats, T, sizes, Q.d, l)
    certs = []
    for bl, s in zip(blocks, sizes):
        kind, data = produce.analyze(bl, s, l, rng)
        assert kind == "irreducible", "factor unexpectedly reducible"
        certs.append(data)
    return dict(p=p, r=r, n=n, l=l, gens=gens, d=Q.d, T=T, sizes=sizes, certs=certs)


def dumps(c):
    out = [f"certB {c['p']} {c['r']} {c['n']} {c['l']}", f"gens {len(c['gens'])}"]
    for g in c["gens"]:
        out.append("gen " + " ".join(str(x) for row in g for x in row))
    out.append(f"dim {c['d']}")
    out.append(f"sizes {len(c['sizes'])} " + " ".join(map(str, c["sizes"])))
    out.append("T")
    for row in c["T"]:
        out.append(" ".join(str(x) for x in row))
    for j, (s, cert) in enumerate(zip(c["sizes"], c["certs"])):
        if s == 1:
            continue
        prog, v, w = cert
        out.append(f"factor {j}")
        out.append(f"prog {len(prog)}")
        out.append(slpmod.dumps(prog))
        out.append("v " + " ".join(map(str, v)))
        out.append("w " + " ".join(map(str, w)))
    return "\n".join(out) + "\n"


def _is_prime(q):
    return q >= 2 and all(q % t for t in range(2, int(q ** 0.5) + 1))


def check(text):
    lines = iter(text.strip().split("\n"))
    tag, p, r, n, l = next(lines).split()
    assert tag == "certB"
    p, r, n, l = int(p), int(r), int(n), int(l)
    # the linear algebra below (inverse of T, Norton's criterion) is over the FIELD F_l, and GL_r(F_p) needs p prime
    assert _is_prime(p), f"p = {p} is not prime"
    assert _is_prime(l), f"l = {l} is not prime"
    K = int(next(lines).split()[1])
    gens = []
    for _ in range(K):
        vals = list(map(int, next(lines).split()[1:]))
        gens.append(tuple(tuple(vals[i * r:(i + 1) * r]) for i in range(r)))
    assert len(bnmod.gl_closure(gens, p, r)) == bnmod.gl_order(p, r), "gens do not generate GL_r(F_p)"
    d = int(next(lines).split()[1])
    parts = next(lines).split()
    k = int(parts[1])
    sizes = list(map(int, parts[2:]))
    assert len(sizes) == k and sum(sizes) == d and all(s > 0 for s in sizes)
    assert next(lines).strip() == "T"
    T = [list(map(int, next(lines).split())) for _ in range(d)]
    bn = bnmod.BN(p, r, n)
    Q = modules.QuotientModule(bn, l)
    assert Q.d == d, f"dimension mismatch: M (x) F_l has dimension {Q.d}, certificate says {d}"
    mats = [Q.rho(g) for g in gens]
    Tinv = fplin.mat_inverse(T, l)            # raises if T is singular
    S = [fplin.mat_mul(fplin.mat_mul(Tinv, m, l), T, l) for m in mats]
    off = []
    o = 0
    for s in sizes:
        off.append(o)
        o += s
    blk = [0] * d
    for j, s in enumerate(sizes):
        for t in range(s):
            blk[off[j] + t] = j
    for M in S:
        for i in range(d):
            for jj in range(d):
                if blk[i] > blk[jj]:
                    assert M[i][jj] % l == 0, "not block upper triangular: U_j is not invariant"
    # Norton on each diagonal block
    rest = list(lines)
    pos = 0
    for j, s in enumerate(sizes):
        F = [[[M[off[j] + a][off[j] + b] for b in range(s)] for a in range(s)] for M in S]
        if s == 1:
            continue
        assert rest[pos] == f"factor {j}", f"expected factor {j}"
        m = int(rest[pos + 1].split()[1])
        prog = slpmod.loads(rest[pos + 2: pos + 2 + m])
        v = list(map(int, rest[pos + 2 + m].split()[1:]))
        w = list(map(int, rest[pos + 3 + m].split()[1:]))
        assert len(v) == s and len(w) == s
        norton.check_norton(F, s, l, prog, v, w)
        pos += 4 + m
    assert pos == len(rest), "trailing garbage"
    return dict(p=p, r=r, n=n, l=l, dim=d, factor_dims=sizes)
