"""Exact peaks of sliding signed sums at width H."""
from math import isqrt,gcd
from itertools import accumulate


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
    data=[]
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

                total[j]+=c*(P[min(m,max(n,t))]-P[min(m,max(n,t-t%H))])
        data.append(total)
    for label,seq in zip(('shared','lone','combined'),[*zip(*data),[sum(t) for t in data]]):
        S=list(accumulate(seq,initial=0))
        if N==1024:assert S[-1]=={'shared':-162,'lone':-1578,'combined':-1740}[label]
        for y in [1,isqrt(N),4*isqrt(N),N]:
            i=max(range(N-y+1),key=lambda k:abs(S[k+y]-S[k]))
            assert sum(seq[i:i+y])==S[i+y]-S[i]
            print(N,label,y,N+i+1,S[i+y]-S[i])
for N in (1024,4096):check(N,24)
