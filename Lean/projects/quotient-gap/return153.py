"""Compute [L,V] and [L,R] exactly. Python 3 and NumPy. No full W(V) at large n."""
from math import gcd,isqrt
from bisect import bisect_right
import numpy as np
def sieve(N):
    z=[1]*(N+1)
    prime=bytearray([1])*(N+1)
    for p in range(2,N+1):
        if not prime[p]:continue
        for i in range(p,N+1,p):
            z[i]*=-1
            if i>p:prime[i]=0
        for i in range(p*p,N+1,p*p):z[i]=0
    for i in range(N+1):
        if gcd(i,6)>1:z[i]=0
    return z,prime

def test(n):
    H=isqrt(3*n*n)
    mu,pr=sieve(max(isqrt(H),H//1957))
    primes=[p for p in range(5,isqrt(H)+1) if pr[p]]
    P=[p for p in range(max(1957,n//1130)+1,H//1957+1) if pr[p]]
    L=sorted((p*r,-mu[r]) for p in P for r in range(1130,1958) if mu[r])
    assert len(L)==252*len(P)>0 and len(set(a for a,v in L))==len(L)
    lo,hi=3*n*n//2,2*n*n
    T=sorted({n,H}|{min(H,max(n,b//a)) for a,v in L for b in (lo,hi)})
    F=dict.fromkeys(T,0)
    for j in (1,5):
        start=n+1+(j-n-1)%6
        acc=0
        while start<=H:
            end=min(H+1,start+6*4000000)
            A=np.arange(start,end,6,dtype=np.int64)
            prod=np.ones_like(A)
            for p in primes:
                i=(-start*pow(6,-1,p))%p
                prod[i::p]*=-p
                if p*p<end:
                    k=(-start*pow(6,-1,p*p))%(p*p)
                    prod[k::p*p]=0
            # Missing prime factor above sqrt(H) occurs at most once.
            Z=np.sign(prod)
            Z[np.abs(prod)!=A]*=-1
            F0=Z.cumsum()
            for b in T[bisect_right(T,start-1):bisect_right(T,end-1)]:
                F[b]+=acc+int(F0[(b-start)//6])
            acc+=int(F0[-1])
            start+=6*len(A)
    A=[a for a,v in L]
    G=[0]
    for a,v in L:G.append(G[-1]+v)
    assert G[-1]==0
    def value(f):
        return sum(v*(f[min(H,hi//a)]-f[max(n,lo//a)]) for a,v in L)
    LL=value({b:G[bisect_right(A,b)] for b in T})
    LV=value(F)
    assert 48*len(P)**2<=LL<=54*len(P)**2
    if n<3000000:
        z,_=sieve(H)
        f=0
        for i in range(n+1,H+1):
            f+=z[i]
            if i in F:assert f==F[i]
    print(n,len(P),len(L),len(T),F[H],LL,LV,LV-LL,flush=True)
for n in (2263139,1130000000,3390000000):test(n)
