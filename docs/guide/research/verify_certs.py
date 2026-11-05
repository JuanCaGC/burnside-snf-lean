"""Independent re-check of the SNF certificates in certs/*.txt (V9 in results_table.md).

For every block it verifies, with plain Python integers on sparse rows (no Lean, no Julia):
  U*A*V = D,  U*Uinv = I,  V*Vinv = I,  D diagonal,
and then computes the cokernel of A with its OWN elimination (unit pivots + gcd Smith on the
remainder), WITHOUT looking at D, and compares it with the group read off D.
Untrusted helper, not part of the Lean build.  Usage (from the repo root):
    python3 -B -I docs/guide/research/verify_certs.py certs/s5_n2.txt certs/s6_n2.txt ...
Uses only the header-checking parser of scripts/export_snf.py.
"""
import sys, re, time, os
_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(_HERE, '..', '..', '..', 'scripts'))
import export_snf as ex   # only the parser (verifies headers)

def sparse(M): return [{j:v for j,v in enumerate(r) if v} for r in M]
def mul(X,Y):  # X,Y list of dict rows
    out=[]
    for r in X:
        acc={}
        for k,v in r.items():
            for j,w in Y[k].items():
                acc[j]=acc.get(j,0)+v*w
        out.append({j:v for j,v in acc.items() if v})
    return out

def snf_diag(rows,n):
    """independent cokernel: unit-pivot elimination then dense gcd-based Smith on remainder"""
    rows=[dict(r) for r in rows if r]
    free=set(range(n)); 
    changed=True
    while changed:
        changed=False
        for i,r in enumerate(rows):
            piv=[j for j,v in r.items() if abs(v)==1]
            if piv:
                j=min(piv,key=lambda c:sum(1 for q in rows if c in q))
                pv=r[j]
                new=[]
                for k,q in enumerate(rows):
                    if k==i: continue
                    if j in q:
                        f=q[j]*pv   # since pv=+-1, q - f*r*? : q[j]-f_*r[j]=0 -> f_=q[j]/pv
                        f_=q[j]*pv
                        for c,v in r.items():
                            nv=q.get(c,0)-f_*v
                            if nv: q[c]=nv
                            else: q.pop(c,None)
                    if q: new.append(q)
                rows=new; free.discard(j); changed=True; break
    cols=sorted({c for r in rows for c in r})
    # columns never touched by remaining rows and not eliminated are free
    touched=set(cols)
    nfree_untouched=len(free-touched)
    # dense remainder
    M=[[r.get(c,0) for c in cols] for r in rows]
    # Smith via repeated gcd elimination
    diag=[]
    m=len(M); k=len(cols)
    t=0
    while t<min(m,k):
        # find nonzero minimal abs entry
        best=None
        for i in range(t,m):
            for j in range(t,k):
                if M[i][j] and (best is None or abs(M[i][j])<abs(M[best[0]][best[1]])): best=(i,j)
        if best is None: break
        i,j=best
        M[t],M[i]=M[i],M[t]
        for r in M: r[t],r[j]=r[j],r[t]
        while True:
            p=M[t][t]; done=True
            for i in range(t+1,m):
                if M[i][t]:
                    q=M[i][t]//p
                    M[i]=[a-q*b for a,b in zip(M[i],M[t])]
                    if M[i][t]: 
                        M[t],M[i]=M[i],M[t]; done=False; break
            if not done: continue
            for j in range(t+1,k):
                if M[t][j]:
                    q=M[t][j]//p
                    for r in M: r[j]-=q*r[t]
                    if M[t][j]:
                        for r in M: r[t],r[j]=r[j],r[t]
                        done=False; break
            if done: break
        diag.append(abs(M[t][t])); t+=1
    # note: this gives diagonal not necessarily chain; combine to invariant factors via primary decomposition
    return diag, nfree_untouched + (len(cols)-len(diag)), 

def primary(diag):
    from collections import Counter
    c=Counter()
    for d in diag:
        if d==1: continue
        x=d;p=2
        while x>1:
            e=0
            while x%p==0: x//=p;e+=1
            if e: c[p**e]+=1
            p+=1
    return dict(sorted(c.items()))

for path in sys.argv[1:]:
    t0=time.time()
    blocks=ex.parse(path)
    for title,M in blocks:
        A=sparse(M['A']);U=sparse(M['U']);V=sparse(M['V']);D=sparse(M['D'])
        m=len(M['A']);n=len(M['A'][0])
        ok1= mul(mul(U,A),V)==D
        ok2= mul(U,sparse(M['Uinv']))==[{i:1} for i in range(m)] if 'Uinv' in M else None
        ok3= mul(V,sparse(M['Vinv']))==[{i:1} for i in range(n)] if 'Vinv' in M else None
        okd= all(i in r and len(r)==1 or not r for i,r in enumerate(D))
        dd=[abs(D[i].get(i,0)) if i<m else 0 for i in range(n)]
        cert_primary=primary([x for x in dd if x!=0]); cert_free=sum(1 for x in dd if x==0)
        diag,free0=snf_diag(A,n)
        ind_primary=primary(diag); ind_free=free0
        print(f"{title} | A {m}x{n} | UAV=D {ok1} UUinv=I {ok2} VVinv=I {ok3} Ddiag {okd} | cert: free {cert_free} tors {cert_primary} | own SNF(A): free {ind_free} tors {ind_primary} | agree {cert_primary==ind_primary and cert_free==ind_free} | {time.time()-t0:.1f}s")
