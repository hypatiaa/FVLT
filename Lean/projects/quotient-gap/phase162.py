"""Integer residuals with floating Fourier diagnostics."""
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
    from cmath import exp,pi
    seq=list(map(sum,data))
    prev=[]
    for q in (6,12,24,48,96,192):
        G=[0]*q
        for n,w in enumerate(seq,N+1):G[n%q]+=w
        assert sum(G)==sum(seq)
        if prev:assert all(prev[i]==G[i]+G[i+q//2] for i in range(q//2))
        prev=G
        Z=[exp(2j*pi*i/q) for i in range(q)]
        peaks=[]
        for a in range(q//2):
            # n^2 and n agree modulo 2, so a+q/2 shifts b by q/2.
            R=[sum(w*Z[(a*r*r+b*r)%q] for r,w in enumerate(G)) for b in range(q)]
            power=q*sum(w*w for w in G)
            assert abs(sum(abs(z)**2 for z in R)-power)<1e-10*max(1,power)
            peaks.extend((round(abs(z),5),a,b) for b,z in enumerate(R))
        best=max(peaks)
        _,a,b=best
        direct=sum(w*Z[(a*n*n+b*n)%q] for n,w in enumerate(seq,N+1))
        assert abs(abs(direct)-best[0])<1e-5
        print(N,q,max(peaks[:q]),best)
check(1024,24)
check(4096,24)
