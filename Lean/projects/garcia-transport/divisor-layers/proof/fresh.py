"""Mask partner wires. Only factor metadata and position enter pair selection."""
import numpy as np, json
from math import isqrt,prod
from bisect import bisect_left
N=2**21
lp=np.zeros(N+1,dtype=np.int64)
w=np.ones(N+1)
for p in range(2,N+1):
    if lp[p]:continue
    lp[p::p]=p
    w[p::p]*=-p/(p+1)
    w[p*p::p*p]=0
w[::2]=w[::3]=0
def prefix(p):
    v=w[::p]
    return np.cumsum(v),np.cumsum(v/np.maximum(1,np.arange(len(v))*p))
s,t=prefix(1)
def wire(n,p):
    l=n//2
    z=2*(s[n-1]-s[l])/n-(t[n-1]-t[l])
    if p!=1:
        a=np.arange((l//p+1)*p,n,p)
        z-=np.sum(w[a]*(2/n-1/a))
    return w[n]*z
def test(X):
    d=isqrt(X)
    primes=[i for i in range(X//2+1,X+1) if lp[i]==i]
    semi=[]
    for i in range(X//2+1,X+1):
        p=i//int(lp[i])
        if p>19 and lp[p]==p and p<lp[i]:semi.append((i,p))
    from functools import lru_cache
    @lru_cache(None)
    def value(n,p):
        return wire(n,p)
    full=np.array([value(n,1) for n in primes]+[value(m,p) for m,p in semi])
    def run(pool):
        pairs=[]
        j=0
        for m,p in pool:
            while j<len(primes) and primes[j]<m-d:j+=1
            if j<len(primes) and primes[j]<=m+d:
                pairs.append((primes[j],m,p))
                j+=1
        a=np.array([value(n,1) for n,m,p in pairs])
        b=np.array([value(m,p) for n,m,p in pairs])
        assert len(set(i for pair in pairs for i in pair[:2]))==2*len(pairs)
        ex=next(([n,m,p,float(u),float(v)] for (n,m,p),u,v in zip(pairs,a,b) if u*v>1e-22),None)
        # Forecast -a. Control shuffles the same revealed source wires.
        for (n,m,p),u,v in zip(pairs,a,b):
            assert abs(u+v)<=3*abs(n-m)/max(n,m)+1/n+3/p
        return dict(unmatched_count=len(full)-2*len(a),unmatched_H=len(semi)-len(primes),
            unmatched_A=float(full.sum()-(a+b).sum()),paired_A=float((a+b).sum()),
            unmatched_abs_A=float(abs(full).sum()-abs(a).sum()-abs(b).sum()),
            paired_abs_A=float(abs(a).sum()+abs(b).sum()),pairs=len(pairs),opposite=int(sum(a*b<0)),example=ex,
            L1_fraction=float(sum(abs(a+b))/sum(abs(a)+abs(b))),
            relative_MSE=float(sum((a+b)**2)/sum(b*b)),
            shuffled_MSE=float(sum((np.random.default_rng(900).permutation(a)+b)**2)/sum(b*b)))
    return dict(X=X,primes=len(primes),semiprimes=len(semi),all_pairs=run(semi),
        balanced=run([(m,p) for m,p in semi if 16*p*p>=X]))
print(json.dumps([test(2**i) for i in range(16,22)],indent=2))
