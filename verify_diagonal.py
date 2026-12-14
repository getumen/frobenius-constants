from itertools import product
from math import inf

def add(F,G):
    H=F.copy()
    for a,c in G.items():
        H[a]=H.get(a,0)+c
        if not H[a]: del H[a]
    return H

def mul(F,G,M):
    H={}
    for a,c in F.items():
        for b,e in G.items():
            z=tuple(x+y for x,y in zip(a,b)); H[z]=(H.get(z,0)+c*e)%M
    return {a:c for a,c in H.items() if c}

def power(F,n,M,d):
    G={(0,)*d:1}
    while n:
        if n%2: G=mul(G,F,M)
        n//=2; F=mul(F,F,M)
    return G

def defect(F,p,heights,M):
    d=len(heights); images=[]
    for i,m in enumerate(heights):
        e=tuple(int(j==i) for j in range(d)); P={tuple(p*x for x in e):1}
        if m!=inf: P[e]=p**m
        images.append(P)
    out={}
    for a,c in F.items():
        T={(0,)*d:c}
        for P,n in zip(images,a): T=mul(T,power(P,n,M,d),M)
        out=add(out,T)
    out=add(out,{a:-c for a,c in power(F,p,M,d).items()})
    return {a:c%M for a,c in out.items() if c%M}

def lift(F,p,heights,k):
    D=defect(F,p,heights,p**(k+1))
    assert all(c%p**k==0 for c in D.values())
    if any(any(x%p for x in a) for a in D): return None
    G={tuple(x//p for x in a):p**k*((-c//p**k)%p) for a,c in D.items()}
    H=add(F,G)
    assert not defect(H,p,heights,p**(k+1))
    return H

def check(p,heights,D,K):
    d=len(heights)
    monomials=[a for a in product(range(D+1),repeat=d) if sum(a)<=D]
    reductions=[{a:c for a,c in zip(monomials,v) if c}
                for v in product(range(p),repeat=len(monomials))]
    pairs=[(f,f) for f in reductions]; counts=[]
    for k in range(1,K+1):
        q=p**(k-1); expected=[]
        for f in reductions:
            res={tuple(x%q for x in a) for a in f}
            if len(res)<=1 and all(a[i]%p**max(0,k-m)==0 for a in res
                                   for i,m in enumerate(heights)):
                expected.append(f)
        assert [f for f,F in pairs]==expected,(p,heights,D,k)
        counts.append(len(pairs))
        if k<K: pairs=[(f,L) for f,F in pairs if (L:=lift(F,p,heights,k)) is not None]
    print(f'p={p}, m={heights}, degree<={D}, checked={len(reductions)}, counts={counts}')

if __name__=='__main__':
    check(2,(inf,),6,5)
    check(2,(2,),6,5)
    check(3,(inf,),5,4)
    check(3,(2,),5,4)
    check(2,(2,3),3,5)
    check(2,(2,inf),3,5)

