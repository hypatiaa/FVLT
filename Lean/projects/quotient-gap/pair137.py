"""Exact mask cutoffs, integer auxiliaries and NumPy DFT checks."""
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
    def group(l,r):
        return [i for i,a in enumerate(S) if l*n<100*a<=r*n and a%25==0]
    L,A,B,C,D=[group(*p) for p in [(100,104),(105,109),(126,130),(110,115),(145,150)]]
    assert all(g[i]==0 for i in L+A+B+C+D)
    def section(u):
        pref=np.r_[0,u.cumsum()]
        return np.array([pref[bisect_right(S,2*n*n//a)]-
            pref[bisect_right(S,3*n*n//(2*a))] for a in S])
    M=int(sum(g))
    b=np.zeros_like(g)
    for j,i in enumerate(L):
        b[i]=(-M*(j+1))//len(L)-(-M*j)//len(L)
    assert sum(b)==-M
    base=g+b
    delta=-M*M+2*int(b@section(g))
    row=section(base)
    left,right,c=(A,B,1) if delta<=0 else (C,D,-2)
    t=min(len(left),len(right))
    H=1
    while (H*t)**2<abs(delta):H+=1
    assert H<=10000 and max(abs(b))<=10000
    trend=int(sum(row[left[:t]]-row[right[:t]]))
    sign=1 if c*trend>=0 else -1
    error=delta
    h=base.copy()
    for j,(i,k) in enumerate(zip(left,right)):
        if error*c>=0: break
        h[i]=sign*H
        h[k]=-sign*H
        error+=2*sign*H*int(row[i]-row[k])+c*(2*j+1)*H*H
    assert error*c>=0 and sum(h)==0 and all(h[g!=0]==g[g!=0])
    # Only now evaluate the two full forms.
    W=lambda u:int(sum(u))**2+int(u@section(u))
    assert W(h)-W(g)==error
    print(n,M,delta,H,sum(h!=g),W(g),W(h),error)
    if n<=30000:
        Q,J=ranks(n,S)
        for a in (g,h):
            f=np.zeros(6*Q)
            f[J]=a
            G=np.fft.fft(f)
            k=np.arange(1,6*Q)
            y=(G[1:]**2).real*np.sin(np.pi*(k%6)/3)/np.tan(np.pi*k/(6*Q))/(6*Q)
            bins={}
            for i,z in zip(k,y):
                if i%3:
                    r=6*Q//gcd(int(i),6*Q)
                    bins[r]=bins.get(r,0)+z
            assert abs(4*G[0].real**2/3+sum(bins.values())-W(a))<1e-5
            if n==10000:print('DC and conductors',round(float(4*G[0].real**2/3),3),[round(float(bins[i]),3) for i in sorted(bins)])
if __name__=='__main__':
    print('n M initial_change H auxiliary_count W W_zero change')
    for n in [10000,20000,30000,50000,100000,200000]:test(n)
