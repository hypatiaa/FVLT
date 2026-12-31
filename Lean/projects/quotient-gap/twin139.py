"""Exact mask cutoffs, exact mask comparison and NumPy DFT checks."""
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

def chi(k):
    return (k%2)*(k%3!=0)*np.where(k%24<12,1,-1)

def test(n):
    mu=sieve(isqrt(3*n*n))
    S=[a for a in range(n+1,len(mu)) if mu[a]]
    g=np.array([mu[a] for a in S])
    Q,J=ranks(n,S)
    N=24*Q
    def wide(t):
        x=abs((t+12*Q)%N-12*Q)
        return (x<4*Q)*2+(x==4*Q)
    def odd(t):return wide(t)-wide(t+12*Q)
    t=np.arange(-4*Q,4*Q+1)
    assert np.all(odd(t+3*Q)+odd(t-3*Q)==2+2*(abs(t)<Q)+(abs(t)==Q))
    p=np.r_[0,g.cumsum()]
    W=g.sum()**2+sum(x*(p[bisect_right(S,2*n*n//a)]-
            p[bisect_right(S,3*n*n//(2*a))]) for a,x in zip(S,g))
    signal=np.zeros(N)
    signal[J]=g
    G=np.fft.fft(signal)
    k=np.arange(1,N)
    a=sqrt(6)/N*chi(k)/np.tan(np.pi*k/N)
    q=np.arange(N)
    assert np.max(abs(np.fft.fft((odd(q+3*Q)+odd(q-3*Q))/2)/N-np.r_[0,a]))<1e-8
    assert abs(sum(a*(G[1:]**2).real)-W)<1e-5
    z=2*np.log(np.array(S)/(3**.25*n))/np.log(4/3)
    T=2*(n//2)
    def calc(v):
        t=(np.arange(-T,T,2)+v)
        c=(np.sinc(t/12)+5*np.sinc(5*t/12))/12
        F=np.concatenate([np.exp((-2j*np.pi/24)*np.outer(t[j:j+128],z))@g for j in range(0,len(t),128)])
        if v==1:assert np.max(abs(2*c-sqrt(6)*chi(t)/(np.pi*t)))<1e-12
        return 2*c@(F**2).real
    nodes,weights=np.polynomial.legendre.leggauss(8)
    integral=sum(w*calc(1+x) for w,x in zip(weights,nodes))/2
    print(n,W,*[round(float(calc(v)),5) for v in (0,.5,1)],round(float(integral),5))
if __name__=='__main__':
    print('n W even half odd integral')
    for n in [40,900,2000,5000]:test(n)
