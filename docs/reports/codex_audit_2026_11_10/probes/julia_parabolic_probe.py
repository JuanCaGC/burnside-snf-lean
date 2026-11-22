"""Independent enumeration of subspaces of F_2^3; no project imports."""
from itertools import combinations
V=frozenset(range(8))
subs=[frozenset(c) for k in (1,2,4,8) for c in combinations(V,k) if 0 in c and all(x^y in c for x in c for y in c)]
lines=[s for s in subs if len(s)==2]
pairs=[(H,Y) for H in lines for Y in subs if H<=Y]
H=frozenset((0,1))
fiber=[Y for Y in subs if H<=Y]
g=lambda x:(x&1)|((x&2)<<1)|((x&4)>>1)
Y=frozenset((0,1,2,3)); gY=frozenset(map(g,Y))
assert len(lines)==7 and len(fiber)==5 and len(pairs)==35
assert frozenset(map(g,H))==H and gY!=Y
print("F2^3 subspaces=",len(subs),"lines=",len(lines),"supergroups_per_line=",len(fiber))
print("dim-H=1 piece rank at n=1:",len(pairs),"single-fiber induction rank:",len(lines))
print("g swaps e2,e3, fixes H=<e1> pointwise, but sends",sorted(Y),"to",sorted(gY))
print("Therefore fiber action does not factor through GL(H) alone.")
