"""Exact signed cut ledger and independent pair-distance computation (Python + NumPy)."""
import numpy as np
from math import isqrt
from random import Random
import sys

def sieve(H):
    p=np.ones(H+1,bool)
    m=np.ones(H+1,np.int64)
    for j in range(2,H+1):
        if p[j]:
            p[2*j::j]=False
            m[j::j]*=-1
            m[j*j::j*j]=0
    m[::2]=m[::3]=0
    return m

def check(n,U,m):
    H=isqrt(3*n*n)
    d=np.flatnonzero(m[n+1:H+1])+n+1
    v=m[d]
    f=U[H]-U[n]+U[np.minimum(H,2*n*n//d)]-U[np.maximum(n,3*n*n//(2*d))]
    keys=16*(d-n)//n
    width=energy=cost=diag=bound=owners=local=positive=negative=alt=0
    seen=np.zeros(d.size,bool)
    W=int(v@f)
    net=0
    for key in np.unique(keys):
        ids=np.flatnonzero(keys==key)
        x=f[ids];s=v[ids]
        low=min(int(x.min()),0); high=max(int(x.max()),0)
        a=np.bincount(x[s>0]-low,minlength=high-low+1)
        b=np.bincount(x[s<0]-low,minlength=high-low+1)
        t=int(s.sum())
        z=a-b
        z[-low]-=t
        cuts=z.cumsum()[:-1]
        # Ordered endpoint transport. Every owner appears exactly once, including singles.
        left=ids[s>0]; right=ids[s<0]
        assert not seen[left].any() and not seen[right].any()
        seen[left]=True;seen[right]=True
        owners+=len(left)+len(right)
        l=np.sort(np.r_[f[left],np.zeros(max(0,-t),dtype=np.int64)])
        r=np.sort(np.r_[f[right],np.zeros(max(0,t),dtype=np.int64)])
        payment=int(abs(l-r).sum())
        e=int(cuts@cuts)
        assert payment==int(abs(cuts).sum()) and int(s@x)==-int(cuts.sum())
        # Independently sum signed distances of unordered pairs in increasing F order.
        # At the test sizes all vector products and prefix scans fit signed int64.
        order=np.argsort(x)
        y=x[order]; u=s[order]
        distance=int(u@(y*u.cumsum()-(u*y).cumsum()))
        assert e==t*int(s@abs(x))-distance
        if n<=2000:
            G=(abs(x[:,None])+abs(x)-abs(x[:,None]-x))//2
            assert int(s@G@s)==e
        g=int(abs(x).sum())
        positive+=int(e>g);negative+=int(e<g)
        width+=high-low
        cost+=payment
        energy+=e;diag+=g
        net+=int(s@x); local+=abs(int(s@x))
        bound+=isqrt((high-low)*e)
        # Diagnostic only: reassign the same sign counts to these frozen levels.
        # This is not a second arithmetic data set.
        sx=np.where(np.arange(len(y))<len(right),-1,1)
        alt+=abs(int(sx@y))
    assert net==W and owners==len(d) and seen.all()
    assert abs(W)<=local<=cost<=bound<=isqrt(width*energy)
    return [n,owners,W,local,cost,width,diag,energy-diag,energy,bound,isqrt(width*energy),positive,negative,alt]

def short_scan():
    # Independent histogram, with integer accumulation within a common width.
    mu=sieve(53000)
    U=mu.cumsum()
    best=(0,1,0)
    for n in range(2,30001):
        H=isqrt(3*n*n)
        d=np.flatnonzero(mu[n+1:H+1])+n+1
        if not len(d):continue
        v=mu[d]
        f=U[H]-U[n]+U[np.minimum(H,2*n*n//d)]-U[np.maximum(n,3*n*n//(2*d))]
        b=16*(d-n)//n
        wid=abs(f).max()+1
        hist=np.bincount(b*2*wid+wid+f,weights=v,minlength=24*wid).astype(np.int64).reshape(12,-1)
        hist[:,wid]-=hist.sum(axis=1)
        cuts=hist.cumsum(axis=1)
        E=int((cuts**2).sum());D=int(abs(f).sum())
        assert E<=3*D
        if E*best[1]>D*best[0]:best=(E,D,n)
    print(best,check(best[2],U,mu))

if __name__=='__main__':
    if '--short' in sys.argv:
        short_scan()
        raise SystemExit
    rng=Random(950101)
    old=[430,900,1000,10000,100000,250000,500000,1000000,2000000]
    old+=rng.sample(range(1001,10000),32)+rng.sample(range(10001,100000),32)
    old+=rng.sample(range(100001,1000000),32)+rng.sample(range(1000001,2000000),12)
    more=Random(121606).sample(range(2000001,4000001),12)
    ns=sorted(set(old+more+list(range(2,2001))))
    mu=sieve(isqrt(3*max(ns)**2))
    assert (mu[5],mu[25],mu[35],mu[385])==(-1,0,1,-1)
    U=mu.cumsum()
    print('n,owners,W,abs_bin_net,L,width,diagonal,cross,energy,bin_bound,global_bound,reinforcing_bins,cancelling_bins,frozen_control_lower')
    for n in ns:print(*check(n,U,mu),sep=',')
