#!/usr/bin/env python3
"""No imports from project: enumerate F2 bases, relations and apartments."""
from itertools import combinations, permutations, product
import json


def span(vs):
    s = {0}
    for v in vs:
        s |= {x ^ v for x in tuple(s)}
    return frozenset(s)


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length()-1
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)


for r in (2,3,4):
    bases = [b for b in combinations(range(1, 2**r), r) if len(span(b)) == 2**r]
    columns = {b:i for i,b in enumerate(bases)}
    flags, apartments = {}, []
    for b in bases:
        a = 0
        for ordered in permutations(b):
            f = tuple(span(ordered[:j]) for j in range(1,r))
            if f not in flags:
                flags[f] = len(flags)
            a ^= 1 << flags[f]
        apartments.append(a)
    relations=[]
    for i,b in enumerate(bases):
        for j,k in combinations(range(r),2):
            left=list(b);left[j]=b[j]^b[k]
            right=list(b);right[k]=b[j]^b[k]
            il=columns[tuple(sorted(left))];ir=columns[tuple(sorted(right))]
            relations.append((1<<i)^(1<<il)^(1<<ir))
            assert apartments[i]^apartments[il]^apartments[ir] == 0
    triangular=[]
    for lower in product(*(range(2**j) for j in range(r))):
        b=tuple((1<<j)|lower[j] for j in range(r))
        triangular.append(apartments[columns[b]])
    rr=rank(relations); ar=rank(apartments); tr=rank(triangular)
    expected=2**(r*(r-1)//2)
    assert len(bases)-rr==ar==tr==expected
    print(json.dumps(dict(r=r,bases=len(bases),flags=len(flags),relations=len(relations),
        relation_rank=rr,quotient_dimension=len(bases)-rr,apartment_rank=ar,
        triangular_rank=tr,expected=expected)))
print('PASS: all apartment identities and ranks, r=2,3,4; no general theorem inferred from these tests')
