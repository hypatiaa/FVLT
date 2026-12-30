"""Run python ray_check.py > ray.csv. All sums use integer endpoints."""
from bisect import bisect_right
from math import gcd,isqrt
from itertools import combinations

def sieve(H):
    mu=[1]*(H+1)
    prime=bytearray([1])*(H+1)
    for p in range(2,H+1):
        if prime[p]:
            for i in range(p,H+1,p):
                prime[i]=0
                mu[i]*=-1
            for i in range(p*p,H+1,p*p):
                mu[i]=0
    for i in range(0,H+1,2): mu[i]=0
    for i in range(0,H+1,3): mu[i]=0
    return mu

def check(n,mu):
    H=isqrt(3*n*n)
    sites=[d for d in range(n+1,H+1) if mu[d]]
    def K(d,e):
        return 1+int(3*n*n<2*d*e<=4*n*n)
    diag=sum(K(d,d) for d in sites)
    exact=[0]*(H+1)
    # First sum all ordered off-diagonal pairs divisible by g on both sides.
    # Descending subtraction retains only those of exact gcd g.
    for g in range(H,0,-1):
        if not mu[g]: continue
        V=[d for d in range((n//g+1)*g,H+1,g) if mu[d]]
        if len(V)<2: continue
        pref=[0]
        for e in V:
            pref.append(pref[-1]+mu[e])
        gross=pref[-1]**2
        for d in V:
            hi=bisect_right(V,2*n*n//d)
            lo=bisect_right(V,3*n*n//(2*d))
            gross+=mu[d]*(pref[hi]-pref[lo])-K(d,d)
        exact[g]=gross-sum(exact[2*g:H+1:g])
    primes=[5,7,11,13,17,19,23,29,31]
    rows={}
    for d in sites:
        out=[]
        for a in primes:
            if d%a: continue
            g=d//a
            if g<=1 or 35*g<=H: continue
            for b in primes:
                if d%b==0: continue
                e=g*b
                if n<e<=H:
                    assert mu[e]==mu[d] and gcd(d,e)==g
                    out.append(e)
        assert len(set(out))==len(out)<=20
        rows[d]=sum(K(d,e) for e in out)
    if n<=2000:
        direct=[0]*(H+1)
        seen={}
        for d,e in combinations(sites,2):
            g=gcd(d,e)
            a,b=d//g,e//g
            assert mu[a]*mu[b]==mu[d]*mu[e]
            used=seen.setdefault((a,b),set())
            assert d not in used and e not in used
            used.update((d,e))
            direct[g]+=2*mu[d]*mu[e]*K(d,e)
        assert direct==exact
    C=exact[1]
    S=sum(exact[2:H//35+1])
    T=sum(exact[max(2,H//35+1):])
    assert T==sum(rows.values()) and T<=40*len(sites)
    assert C+S+T==sum(exact)
    if n==900: assert (C,S+T,diag)==(-424,424,254)
    print(n,len(sites),C,S,T,S+T,C+S+T,diag,sum(exact)+diag,max(rows.values(),default=0),sep=',')

if __name__=='__main__':
    ns=[40,899,900,901,1000,2000,10000,50000,100000,184020,200000]
    mu=sieve(isqrt(3*max(ns)**2))
    print('n,D,coprime,small_shared,positive_tail,shared,off_diagonal,diagonal,W,max_tail_row',flush=True)
    for n in ns: check(n,mu)
