"""Exact integer and rational checks. Python 3, no external packages."""
from math import isqrt,gcd
from fractions import Fraction as F
from collections import defaultdict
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


def test(n):
    m=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(m)) if m[a]]
    q,J=ranks(n,V)
    N=6*q
    buckets=defaultdict(lambda:[[],[]])
    for (a,x),(b,y) in combinations(zip(V,J),2):
        g=gcd(a,b)
        p,r=(a+b)//(2*g),(b-a)//(2*g)
        assert gcd(p,r)==1 and (g*(p-r),g*(p+r))==(a,b)
        h=min((x+y)%N,(-x-y)%N)
        assert h!=q and (h<q)==(3*n*n<2*a*b<=4*n*n)
        buckets[-2*p*r,x+y][int(m[a]*m[b]>0)].append((a,b))
    if n==216:
        assert buckets[-660,262]==[[(329,331)],[(305,355)]]
        assert [J[V.index(a)] for a in (329,331,305,355)]==[129,133,60,202]
        # Exact period contributions to one ordered strip entry.
        old=F(1,3)
        d=3
        while d<=N:
            value=sum(F(2*(min(t,N-t)<q)+(min(t,N-t)==q),2*(N//d))
                      for t in range(262%d,N,d))
            print(d,value-old)
            old=value
            d*=2
        assert old==0
    taken=set()
    raw=used=0
    for minus,plus in buckets.values():
        raw+=min(len(minus),len(plus))
        for ab in minus:
            for cd in plus:
                if len(set(ab+cd))==4 and taken.isdisjoint(ab+cd):
                    taken.update(ab+cd)
                    used+=1
                    break
    assert 4*used==len(taken)
    print('n sites pairs distinct-keys matches greedy-disjoint:',n,len(V),len(V)*(len(V)-1)//2,len(buckets),raw,used)
for n in (40,216,900,2000,5000):test(n)
