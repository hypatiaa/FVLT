"""Python plus NumPy. Raw forward FFT. Diagnostics use D=2 separately."""
import numpy as np
from math import log

def audit(n):
    N=4*n
    b=int(n**.45)
    assert b**20 <= n**9 < (b+1)**20
    mu=np.ones(N+1,dtype=np.int64)
    primes=np.ones_like(mu)
    for p in range(2,N+1):
        if primes[p]:
            primes[p::p]=0
            mu[p::p]*=-1
            mu[p*p::p*p]=0
    m=np.arange(1,N+1)
    k=np.minimum(np.arange(N),N-np.arange(N))
    chord=2*np.sin(np.pi*k/N)
    f=mu[m]*(m>n)*np.isin(m%6,[1,5])
    mask=b*chord<=4
    assert np.all(b*chord<=log(n)**32)
    fft=np.fft.fft
    def energy(z):
        return float(np.sum(np.abs(z[mask])**2))
    phase=np.exp(2j*np.pi*(m%3)/3)
    raw=fft(f)
    plus=fft(f*phase)
    minus=fft(f*phase.conj())
    A,B=[fft(f*(m%6==r)) for r in [1,5]]
    assert np.allclose(abs(raw)**2+abs(plus)**2+abs(minus)**2,3*(abs(A)**2+abs(B)**2))
    total=(energy(raw)+2*energy(plus))/3
    assert np.isclose(total,energy(A)+energy(B))
    approx=energy(np.roll(raw,round(N/3)))
    assert np.isclose(approx,energy(plus))==(N%3==0)
    acc=total
    for j in range(6):
        q=3*2**j
        E=R=0.
        hits=np.zeros_like(m)
        for r in range(q):
            sel=m%q==r
            hits+=sel
            part=f*sel
            E+=energy(fft(part))
            R+=energy(fft(part*np.where(m%(2*q)==r,1,-1)))
        assert (hits==1).all() and np.isclose(acc,2**j*E)
        if j==0: assert np.isclose(E,R)
        print(n,b,mask.sum(),q,round(E,4),round(R,4),round(energy(plus),4),round(approx,4),sep=',')
        acc+=2**j*R

print('n,b,bins,q,layer,detail,carrier,nearest_bin')
for n in (900,10000):
    audit(n)
