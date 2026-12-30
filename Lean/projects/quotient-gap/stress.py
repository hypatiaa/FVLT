"""Additional deterministic cut tests, separate from graph optimization."""
from nearby_check import sieve, actual, flow
from math import isqrt
from random import Random
import numpy as np
r=Random(950101)
ns=sorted(r.sample(range(1001,10000),32)+r.sample(range(10001,100000),32)
          +r.sample(range(100001,1000000),32)+r.sample(range(1000001,2000000),12))
mu,_=sieve(isqrt(3*max(ns)**2))
U=np.r_[0,mu[1:].cumsum(dtype=np.int64)]
V=U-U[np.arange(len(U))//2]
poly=mu.copy()
poly[2::2]=-mu[1:1+len(poly[2::2])]
assert np.array_equal(V,np.r_[0,poly[1:].cumsum(dtype=np.int64)])
print("n,r,W,pairs,shared,cost,singles,levels,max_imbalance,abs_sign_sum")
for n in ns:
    H,d,v,f=actual(n,mu)
    W=int(v@f)
    pairs,shared,cost=flow(n,d,v,f,W,True)
    # Independent cut calculation. Verify prefix assembly and the signed sum.
    assert np.array_equal(f,U[H]-U[n]+U[np.minimum(H,2*n*n//d)]-U[np.maximum(n,3*n*n//(2*d))])
    keys=16*(d-n)//n
    layers=peak=paid=signed=pad=0
    for g in np.unique(keys):
        b=f[keys==g];sign=v[keys==g]
        low=min(int(b.min()),0);high=max(int(b.max()),0)
        charge=np.zeros(high-low+1,dtype=np.int64)
        np.add.at(charge,b-low,sign)
        charge[-low]-=int(sign.sum())
        imbalance=charge.cumsum()[:-1]
        layers+=len(imbalance)
        peak=max(peak,int(abs(imbalance).max(initial=0)))
        paid+=int(abs(imbalance).sum())
        signed-=int(imbalance.sum())
        pad+=abs(int(sign.sum()))
    assert signed==W and paid==cost and pad==len(d)-2*pairs
    print(n,len(d),W,pairs,shared,cost,pad,layers,peak,abs(int(v.sum())),sep=',')
