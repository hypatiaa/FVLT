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



from bisect import bisect_right
from itertools import accumulate

def test(n):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    Q,J=ranks(n,V)
    ticks={j%Q for j in J}
    assert len(ticks)==len(V) and ticks.isdisjoint({-j%Q for j in J})
    def W(g):
        p=list(accumulate(g,initial=0))
        return p[-1]**2+sum(x*(p[bisect_right(V,2*n*n//a)]-
                              p[bisect_right(V,3*n*n//(2*a))]) for x,a in zip(g,V))
    g=[mu[a] for a in V]
    print(n,len(g),sum(g),Q,W(g),W(sorted(g)),W(sorted(g,reverse=True)))
if __name__=='__main__':
    print('n D M Q actual ascending descending')
    for n in [40,900,2000,10000,50000]:test(n)
