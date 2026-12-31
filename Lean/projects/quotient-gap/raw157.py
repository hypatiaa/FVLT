"""Exact finite stress test. Actual Mobius signs only."""
from math import isqrt,gcd
from bisect import bisect_right
from itertools import accumulate

def run(n):
    m=isqrt(3*n*n)
    mu=[1]*(m+1)
    seen=bytearray(m+1)
    for p in range(2,m+1):
        if seen[p]:continue
        for i in range(p,m+1,p):
            seen[i]=1
            mu[i]*=-1
        for i in range(p*p,m+1,p*p):mu[i]=0
    V=[i for i in range(n+1,m+1) if mu[i] and gcd(i,6)==1]
    L={3*n*n//(2*a):a for a in V}
    U={2*n*n//b:b for b in V}
    assert len(L)==len(U)==len(V)
    J=L.keys()&U.keys()
    assert all(abs(4*L[t]-3*U[t])==1 for t in J)
    assert len({v for t in J for v in (L[t],U[t])})==2*len(J)
    print(n,len(V),len(J),sum(mu[L[t]]==mu[U[t]] for t in J))
    P=list(accumulate((mu[i] for i in V),initial=0))
    def F(t):return P[bisect_right(V,t)]
    W=P[-1]**2+sum(mu[a]*(F(2*n*n//a)-F(3*n*n//(2*a))) for a in V)
    for H in (6,24,96,384):
        def G(t):return F(t-t%H)
        coarse=P[-1]**2+sum(mu[a]*(G(2*n*n//a)-G(3*n*n//(2*a))) for a in V)
        joint=sum((mu[U[t]]-mu[L[t]])*(F(t)-G(t)) for t in J)
        lone=sum(mu[U[t]]*(F(t)-G(t)) if t in U else -mu[L[t]]*(F(t)-G(t)) for t in L.keys()^U.keys())
        assert coarse+joint+lone==W
        print(H,W,coarse,joint,lone)
for n in (900,10000,100000,1000000):run(n)
