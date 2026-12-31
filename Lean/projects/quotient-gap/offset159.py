"""Exact signed dyadic totals, comparing prefixes with offset sums."""
from math import isqrt,gcd
from itertools import accumulate
from collections import defaultdict

def check(N,H):
    end=4*N
    mu=[1]*(end+1)
    seen=bytearray(end+1)
    for p in range(2,end+1):
        if seen[p]:continue
        for i in range(p,end+1,p):
            seen[i]=1
            mu[i]*=-1
        for i in range(p*p,end+1,p*p):mu[i]=0
    f=[v if gcd(i,6)==1 else 0 for i,v in enumerate(mu)]
    P=list(accumulate(f))
    lookup=[defaultdict(list),defaultdict(list)]
    signed=[0,0]
    absolute=[0,0]
    for n in range(N+1,2*N+1):
        m=isqrt(3*n*n)
        V=[a for a in range(n+1,m+1) if f[a]]
        L={3*n*n//(2*a):a for a in V}
        U={2*n*n//b:b for b in V}
        assert len(L)==len(U)==len(V)
        total=[0,0]
        for t in L.keys()|U.keys():
            j=int(t not in L or t not in U)
            a,b=L.get(t,0),U.get(t,0)
            if not j:
                assert max(4*a,3*b)*t<=6*n*n<min(4*a,3*b)*(t+1)
            c=f[b]-f[a]
            if c:
                lookup[j][t].append((n,m,c))
                total[j]+=c*(P[min(m,max(n,t))]-P[min(m,max(n,t-t%H))])
        for j in range(2):
            signed[j]+=total[j]
            absolute[j]+=abs(total[j])
    for j in range(2):
        value=cap=0
        for t,rows in lookup[j].items():
            for i in range(t%H):
                if f[t-i]:
                    z=sum(c for n,m,c in rows if n<t-i<=m)
                    value+=f[t-i]*z
                    cap+=abs(z)
        assert signed[j]==value
        print(N,H,('shared','lone')[j],value,absolute[j],cap)
for N in (128,256,512,1024):check(N,24)
