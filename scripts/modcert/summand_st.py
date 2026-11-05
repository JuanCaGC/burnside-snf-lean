"""R8: is St (x) det^j a SUBMODULE (hence, St being projective = injective, a direct summand) of M (x) F_p ?  Hom space St_j -> M (x) F_p."""
import sys
from . import bn as bnmod, cert_st, modules, steinberg
from .identify_ord import find_embedding
p, r, n = map(int, sys.argv[1:4])
l = p
gens = bnmod.standard_generators(p, r)
Q = modules.QuotientModule(bnmod.BN(p, r, n), l)
M = [Q.rho(g) for g in gens]
St = steinberg.SteinbergModule(p, r, l, gens)
for j in range(p - 1):
    emb = find_embedding(cert_st.twisted(St, gens, p, l, j), M, St.d, Q.d, l)
    print(f"p={p} r={r} n={n}: injective G-map St(x)det^{j} -> M(x)F_p exists:", emb is not None)
