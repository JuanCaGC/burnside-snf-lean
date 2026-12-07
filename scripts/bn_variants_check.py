#!/usr/bin/env python3
"""How the printed relation (B) of B_n(H) changes B_n(Z/3), compared with BC_n(C_3) from the definition (Python, exact integers).

For G = C_3 (abelian, one nontrivial subgroup H = C_3, Y = C_3, characters Z/3) it computes, for n = 2..5, the abelian groups
  BC   : BC_n(C_3) from (V), (4.1), (4.2) of the paper (Theta_2 = 0 here because <b1-b2> = Z/3 contains every b_k);
         for n = 2 this is the group of `SNFCert.Lib.Examples.BC2_C3_generic` (Z), which Lean proves from the model;
  op   : B_n(Z/3) with the OPERATIONAL relations of `SNFCert.Roadmap.Thm52.relB` ((V), (D), (B) on non-zero entries);
  y2022: B_n(Z/3) with the relation (B) as printed in the PDFs of 3 May 2022 and 15 Jan 2024, p. 5 (case split b1 = b2);
  v1   : B_n(Z/3) with (B) as printed in arXiv v1, section 3 (one formula beta = beta_1 + beta_2 for ALL tuples);
  v1V  : the same plus (V).
Tuples are multisets (relation (O)), zeros allowed, at least one non-zero entry.  The smith routine below is this file's own
(exact integer elimination); nothing is imported from the repository.  This is a computation, not a proof, and not a Lean check.
usage: python3 scripts/bn_variants_check.py          (prints one line per n; takes well under a second)
"""
import itertools, sys
from collections import Counter
def snf_group(rows, ncols):
    """abelian group Z^ncols / rowspan, by exact integer elimination -> (free rank, sorted torsion>1)"""
    M=[r[:] for r in rows if any(r)]
    rank=0; diag=[]
    m=len(M)
    r=0
    cols=list(range(ncols))
    A=M
    # simple Smith via repeated pivoting
    A=[row[:] for row in A]
    rows_n=len(A)
    t=0
    while t<min(rows_n,ncols):
        # find nonzero with min abs in submatrix
        best=None
        for i in range(t,rows_n):
            for j in range(t,ncols):
                if A[i][j]!=0 and (best is None or abs(A[i][j])<abs(A[best[0]][best[1]])): best=(i,j)
        if best is None: break
        i,j=best
        A[t],A[i]=A[i],A[t]
        for row in A: row[t],row[j]=row[j],row[t]
        done=False
        while not done:
            done=True
            p=A[t][t]
            for i in range(t+1,rows_n):
                q=A[i][t]//p
                if q: A[i]=[a-q*b for a,b in zip(A[i],A[t])]
                if A[i][t]!=0:
                    A[t],A[i]=A[i],A[t]; done=False; break
            if not done: continue
            p=A[t][t]
            for j in range(t+1,ncols):
                q=A[t][j]//p
                if q:
                    for row in A: row[j]-=q*row[t]
                if A[t][j]!=0:
                    for row in A: row[t],row[j]=row[j],row[t]
                    done=False; break
            if done:
                p=A[t][t]
                for i in range(t+1,rows_n):
                    for j in range(t+1,ncols):
                        if A[i][j]%p!=0:
                            A[t]=[a+b for a,b in zip(A[t],A[i])]; done=False; break
                    if not done: break
        diag.append(abs(A[t][t])); t+=1
    free=ncols-len([d for d in diag if d])
    tors=sorted(d for d in diag if d>1)
    return free,tors

def canon(t): return tuple(sorted(t))

def group_C3(n, kind):
    p=3
    if kind=='BC':   # symbols: multisets of 1..n nonzero chars of Z/3 (G abelian, H=Y=C3): (V),(4.1),(4.2), Theta2=0 since <delta>=Z/3
        gens=[canon(t) for r in range(1,n+1) for t in itertools.combinations_with_replacement(range(1,p),r)]
    else:            # n-tuples with zeros allowed, at least one nonzero
        gens=[canon(t) for t in itertools.combinations_with_replacement(range(p),n) if any(t)]
    idx={g:i for i,g in enumerate(gens)}
    rels=[]
    def vec(terms):
        v=[0]*len(gens)
        for c,t in terms: v[idx[canon(t)]]+=c
        return v
    for g in gens:
        r=len(g)
        for i in range(r):
            for j in range(r):
                if i==j: continue
                bi,bj=g[i],g[j]
                rest=[g[k] for k in range(r) if k not in (i,j)]
                if kind=='BC':
                    if (bi+bj)%p==0: rels.append(vec([(1,g)]))                       # (V)
                    if bi==bj:
                        rels.append(vec([(1,g),(-1,tuple(sorted(rest+[bj])))]))      # (4.1) delete one copy
                    else:
                        d=(bi-bj)%p
                        b1=tuple(rest+[d,bj]); b2=tuple(rest+[bi,(bj-bi)%p])
                        rels.append(vec([(1,g),(-1,b1),(-1,b2)]))
                elif kind=='op':                                                     # operational (V),(D),(B nonzero)
                    if bi and bj and (bi+bj)%p==0: rels.append(vec([(1,g)]))
                    if bi and bi==bj:
                        rels.append(vec([(1,g),(-1,tuple(rest+[0,bj]))]))
                    if bi and bj and bi!=bj:
                        b1=tuple(rest+[(bi-bj)%p,bj]); b2=tuple(rest+[bi,(bj-bi)%p])
                        rels.append(vec([(1,g),(-1,b1),(-1,b2)]))
                elif kind in('v1','v1V'):                                             # v1 (B) for ALL tuples; v1V adds (V)
                    b1=tuple(rest+[(bi-bj)%p,bj]); b2=tuple(rest+[bi,(bj-bi)%p])
                    rels.append(vec([(1,g),(-1,b1),(-1,b2)]))
                    if kind=='v1V' and bi and bj and (bi+bj)%p==0: rels.append(vec([(1,g)]))
                elif kind=='y2022':                                                   # 2022/2024 printed (B): split on b1=b2
                    if bi==bj: rels.append(vec([(1,g),(-1,tuple(rest+[0,bj]))]))
                    else:
                        b1=tuple(rest+[(bi-bj)%p,bj]); b2=tuple(rest+[bi,(bj-bi)%p])
                        rels.append(vec([(1,g),(-1,b1),(-1,b2)]))
    # for 'v1'/'y2022' also relation for generators where a produced tuple is not a generator? (all produced have a nonzero entry)
    return snf_group(rels,len(gens)),len(gens)
for n in (2,3,4,5):
    out=[]
    for kind in ('BC','op','y2022','v1','v1V'):
        (free,tors),ng=group_C3(n,kind)
        out.append(f"{kind}: Z^{free} x {tors}")
    print(f"n={n}:", " | ".join(out))
