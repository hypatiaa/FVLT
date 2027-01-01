"""Integer counts, rational enclosures. Python 3 standard library."""
from math import isqrt,gcd
from fractions import Fraction as F
from functools import lru_cache
from random import Random

S=10**9
# zeta(2) bounded by partial sum with integral tails and directed rounding
J=100000
z0=sum(S//(i*i) for i in range(1,J+1))
lo=F(S,2*(z0+J+S//J+1));hi=F(S,2*(z0+S//(J+1)))
@lru_cache(None)
def weight(n):
    a=b=1
    d=2
    while d*d<=n:
        if n%d==0:
            a*=d;b*=d+1
            while n%d==0:n//=d
        d+=1
    if n>1:a*=n;b*=n+1
    return F(a,b)
def ceil(x):return -(-x.numerator//x.denominator)
def fl(x):return x.numerator//x.denominator
print('X,L,b,U,T,R,identities,tailPairs,pairs,actual,shuffle,mainLoE6,mainHiE6,maxErrorE6,absoluteSiteErrorE6')
def test(h):
    X=h**3;end=isqrt(3*X*X)
    L=1<<((h*h).bit_length()-2)
    mu=[1]*(end+1)
    pr=bytearray([1])*(end+1)
    for p in range(2,end+1):
        if pr[p]:
            for i in range(p,end+1,p):mu[i]*=-1;pr[i]=0
            for i in range(p*p,end+1,p*p):mu[i]=0
    mob=mu.copy()
    for p in (2,3):
        for i in range(p,end+1,p):mu[i]=0
    I=[i for i in range(X+1,end+1) if mu[i]]
    vals=[mu[i] for i in I];Random(X).shuffle(vals)
    g=mu.copy()
    for i,v in zip(I,vals):g[i]=v
    R=2*ceilRoot(X**489,1000)
    divisors=[[] for _ in range(R+13)]
    factors=[[] for _ in divisors]
    for d in range(1,len(divisors)):
        for j in range(d,len(divisors),d):divisors[j].append(d)
        if len(divisors[d])==2:
            for j in range(d,len(divisors),d):factors[j].append(d)
    checks=0
    for r in range(1,R+1):
        for s in range(r+1,r+13):
            acc=F(0)
            for d in divisors[s]:
                coef=F(1)
                for p in factors[d]:
                    if 6*r%p:coef/=p+1
                acc+=coef*mob[s//d]
            assert acc==mu[s]*weight(s)*(gcd(r,s)==1)
            checks+=1
    assert checks==R*12
    for b in [X+L,(X+end)//2,end-L//3]:
        U=min(L,end-b)
        for r in range(1,R+1):
            prev=var=F(0)
            for t in range(1,13):
                a=max(0,min(F(b,r),F(b+U,r+t))-max(F(b-L,r),F(b,r+t)))
                var+=abs(a-prev);prev=a
            assert var<=2*F(L,r)
        count=total=shuf=dl=du=absErr=0
        for t in range(2,13,2):
            for r in range(1,R+1):
                s=r+t
                if not mu[r]*mu[s] or gcd(r,t)!=1:continue
                left=max(F(b-L,r),F(b,s));right=min(F(b,r),F(b+U,s))
                if right<=left:continue
                w=(right-left)*weight(r)*weight(s)
                mn=fl(w*lo*S);mx=ceil(w*hi*S)
                c=0
                for m in range(fl(left)+1,fl(right)+1):
                    x=m*r;y=m*s
                    assert b-L<x<=b<y<=b+U
                    if mu[x]*mu[y]:
                        assert mu[x]*mu[y]==mu[r]*mu[s]
                        shuf+=g[x]*g[y];c+=1
                absErr+=max(abs(c*S-mn),abs(c*S-mx))
                if mu[r]*mu[s]<0:mn,mx=-mx,-mn
                dl+=mn;du+=mx
                count+=c;total+=c*mu[r]*mu[s]
            if t in [2,6,12]:
                pairs=direct=ctrl=miss=tail=tailCtrl=0
                for m in range(1,L,2):
                    if not mu[m]:continue
                    for r in range((b-L)//m+1,b//m+1):
                        x=m*r
                        if not mu[x]:continue
                        for s in range(b//m+1,min(r+t,(b+U)//m)+1):
                            y=m*s
                            if mu[y] and gcd(r,s)==1:
                                pairs+=1;direct+=mu[x]*mu[y];ctrl+=g[x]*g[y]
                                if r>R:miss+=1;tail+=mu[x]*mu[y];tailCtrl+=g[x]*g[y]
                assert (pairs-miss,direct-tail,ctrl-tailCtrl)==(count,total,shuf)
                err=max(abs(direct*S-dl),abs(direct*S-du))
                assert err<=absErr+miss*S
                print(X,L,b,U,t,R,R*t,miss,pairs,direct,ctrl,dl//1000,-(-du//1000),-(-err//1000),-(-(absErr+miss*S)//1000),sep=',')
def ceilRoot(a,d):
    l=0;r=1
    while r**d<a:r*=2
    while r-l>1:
        c=(l+r)//2
        if c**d<a:l=c
        else:r=c
    return r
for h in [16,32,64,100,128]:test(h)
