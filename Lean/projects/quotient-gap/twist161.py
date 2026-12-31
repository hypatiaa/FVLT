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
    for label,seq in zip(('shared','lone','combined'),[*zip(*data),[sum(t) for t in data]]):
        prev=[]
        print(N,label,sum(seq),sum(map(abs,seq)))
        for q in (6,12,24,48,96,192):
            G=[0]*q
            for n,w in enumerate(seq,N+1):G[n%q]+=w
            assert sum(G)==sum(seq)
            if prev:assert all(prev[i]==G[i]+G[i+q//2] for i in range(q//2))
            prev=G
            R=[sum(w*exp(2j*pi*((k*r)%q)/q) for r,w in enumerate(G)) for k in range(q)]
            power=q*sum(w*w for w in G)
            assert abs(sum(abs(z)**2 for z in R)-power)<1e-10*max(1,power)
            k=max(range(q//2+1),key=lambda k:abs(R[k]))
            print(q,k,round(abs(R[k]),3))
check(1024,24)
check(4096,24)
