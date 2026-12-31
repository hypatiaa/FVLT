"""Exact integer clock folds. Helpers from grid_check.py and clock_check.py."""
from bisect import bisect_left,bisect_right
from fractions import Fraction as F
from collections import Counter
from math import isqrt,gcd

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

def refresh(n,V,f):
    w=f.copy()
    while True:
        active=[i for i,x in enumerate(w) if x]
        if len(active)<2: return w
        gap={i:min(V[i]-V[active[j-1]] if j else n,
                   V[active[j+1]]-V[i] if j+1<len(active) else n)
             for j,i in enumerate(active)}
        changed=False
        h=1
        while h<max(gap.values()):
            for i,d in gap.items():
                if not w[i] or not h<d<=2*h: continue
                a=V[i]
                choices=(j for j in range(bisect_left(V,a-2*h),bisect_right(V,a+2*h)) if w[j]==-w[i])
                j=min(choices,key=lambda k:(abs(V[k]-a),k),default=None)
                if j is not None:
                    assert w[i]*w[j]==-1
                    w[i]=w[j]=0
                    changed=True
            h*=2
        if not changed: return w

def ranks(n,V):
    Q=F(16,9)
    parts=[]
    for a in V:
        z=F(a**4,3*n**4)
        i=next(i for i in (-2,-1,0,1) if z<Q**(i+1))
        r=z/Q**i
        assert 1<r<Q
        parts.append((i,r))
    lower=sorted({min(r,Q/r) for i,r in parts if r*r!=Q})
    q=1<<(2*len(V)+2).bit_length()
    ticks={r:j*q//(2*(len(lower)+1)) for j,r in enumerate(lower,1)}
    ticks.update({Q/r:q-v for r,v in list(ticks.items())})
    J=[i*q+(q//2 if r*r==Q else ticks[r]) for i,r in parts]
    assert J==sorted(set(J))
    return q,J

for n in (40,100,200,400,800,900,2000,6400):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    assert all(gcd(a,6)==1 for a in V)
    q,J=ranks(n,V)
    N=6*q
    A=[i for i,a in enumerate(V) if 8*a<=9*n]
    B=[i for i,b in enumerate(V) if 8*b>13*n]
    H=[2 if min(t,N-t)<q else int(min(t,N-t)==q) for t in range(N)]
    f=[int(mu[a]) for a in V]
    for label,w in [('full',f),('refresh',refresh(n,V,f))]:
        x,y=sum(w[i] for i in A),sum(w[j] for j in B)
        pairs=Counter()
        for i in A:
            for j in B:
                a,b=V[i],V[j]
                assert 2*a-b<n and 2*b-a>2*n and 3*n*n<2*a*b<=4*n*n
                t=(J[i]+J[j])%N
                assert H[t]==2
                pairs[t]+=w[i]*w[j]
        d=3
        P=F(x*y,3)
        C=[]
        while d<=N:
            folded=[sum(H[k::d]) for k in range(d)]
            new=F(sum(v*folded[t%d] for t,v in pairs.items()),2*(N//d))
            C.append(new-P)
            P=new
            d*=2
        assert P==x*y and 2*sum(C)==F(4*x*y,3)
        print(n,label,len(A),len(B),x,y,4*x*y,2*sum(C))
        if n==2000:print('one direction',*[str(v) for v in C])
