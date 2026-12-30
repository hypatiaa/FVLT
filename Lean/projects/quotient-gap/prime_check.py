"""Integer checks on prime transfer. Run python prime_check.py > prime.csv."""
from math import isqrt
from itertools import accumulate

def sieve(h):
    mu=[1]*(h+1)
    primes=bytearray([1])*(h+1)
    for p in range(2,h+1):
        if primes[p]:
            for i in range(p,h+1,p):
                primes[i]=0
                mu[i]*=-1
            for i in range(p*p,h+1,p*p):
                mu[i]=0
    for i in range(h+1):
        if i%2==0 or i%3==0:
            mu[i]=0
    return mu

def check(n,mu):
    t=n//100
    h=isqrt(3*n*n)
    sites=[d for d in range(n+1,h+1) if mu[d]]
    U=[u for u in range(25*t+1,26*t+1) if mu[5*u]]
    E=[e for e in sites if 125*t<e<=130*t]
    for u in U:
        assert mu[5*u]==-mu[u] and u%5
        assert n<5*u<=h<7*u
    if U and E:
        assert 3*n*n<2*5*U[0]*E[0]<=2*5*U[-1]*E[-1]<=4*n*n
    signed=-sum(mu[u] for u in U)*sum(mu[e] for e in E)
    absolute=len(U)*len(E)
    if n<=5000:
        assert signed==sum(mu[5*u]*mu[e] for u in U for e in E)
        assert absolute==sum(abs(mu[5*u]*mu[e]) for u in U for e in E)
    # Each d has one owner. The cofactor grouping is not vertex matching.
    owners={}
    for d in sites:
        p=next((j for j in range(5,isqrt(d)+1,2) if d%j==0),d)
        u=d//p
        assert p>=5 and mu[p]==-1 and mu[d]==-mu[u]
        owners.setdefault(u,[]).append(p)
    assert all(owners[u]==[5] for u in U)
    P=list(accumulate(mu[:h+1]))
    T=P[h]-P[n]
    def row(d):
        return T+P[min(h,2*n*n//d)]-P[max(n,3*n*n//(2*d))]
    W=sum(mu[d]*row(d) for d in sites)
    regroup=-sum(mu[u]*sum(row(p*u) for p in ps) for u,ps in owners.items())
    assert W==regroup
    print(n,len(sites),len(owners),len(U),len(E),absolute,signed,W,sep=',')

print('n,sites,cofactors,U,E,rectangle_absolute,rectangle_signed,full_W')
mu=sieve(isqrt(3*200000**2))
for n in [*range(100,5100,100),10000,20000,50000,100000,200000]:
    check(n,mu)
