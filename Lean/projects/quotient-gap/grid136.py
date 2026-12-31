"""Exact mask cutoffs, floating quadrature and NumPy DFT checks."""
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



import numpy as np
from math import sqrt
from bisect import bisect_right

def test(n):
    mu=sieve(isqrt(3*n*n))
    S=[a for a in range(n+1,len(mu)) if gcd(a,6)==1]
    g=np.array([mu[a] for a in S])
    t=np.arange(1,n+1,dtype=float)
    c=-np.sum(np.array(mu[1:n+1])/t)
    # Clipped lower rounding cells with eight-point Gauss integration.
    bounds=np.array([n]+S[1:]+[sqrt(3)*n])
    x,w=np.polynomial.legendre.leggauss(8)
    h=np.diff(bounds)/2
    v=sum(c*h*y/np.log(bounds[:-1]+h*(1+z)) for z,y in zip(x,w))
    p=np.r_[0,v.cumsum()]
    b=np.diff(np.floor(p)).astype(int)
    assert max(abs(v))<=1 and max(abs(b))<=1
    assert np.ptp(p-np.floor(p))<1
    def B(u,v):
        pref=np.r_[0,v.cumsum()]
        return u.sum()*v.sum()+sum(x*(pref[bisect_right(S,2*n*n//a)]-
            pref[bisect_right(S,3*n*n//(2*a))]) for a,x in zip(S,u))
    def W(u):return B(u,u)
    assert abs(W(g-v)-W(g-b))<=8*len(S)
    assert W(g-b)+2*B(g,b)-W(b)==W(g)
    Q,J=ranks(n,S)
    f=np.zeros(6*Q)
    f[J]=g-b
    G=np.fft.fft(f)
    k=np.arange(1,6*Q)
    y=(G[1:]**2).real*np.sin(np.pi*(k%6)/3)/np.tan(np.pi*k/(6*Q))/(6*Q)
    bins={}
    for i,a in zip(k,y):
        if i%3:
            r=6*Q//gcd(int(i),6*Q)
            bins[r]=bins.get(r,0)+a
    assert abs(4*G[0].real**2/3+sum(bins.values())-W(g-b))<1e-5
    print(n,round(c,7),sum(b),round(W(g-v),3),W(g-b),2*B(g,b)-W(b),W(g))
    if n==900:print('conductors',[(i,round(bins[i],4)) for i in sorted(bins)])
if __name__=='__main__':
    print('n c Bmass centered integer correction W')
    for n in [40,900,2000,10000,100000]:test(n)
