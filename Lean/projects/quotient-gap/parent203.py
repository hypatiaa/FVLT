"""Independent sieve, two prime assignments, and direct sliding moments."""
import numpy as np
from math import isqrt
import csv,sys
from pathlib import Path
sizes=[125,216,1000,8000,64000,512000,1000000,8000000]
N=2*max(sizes)+2
mu=np.ones(N+1,dtype=np.int8)
hi=np.zeros(N+1,dtype=np.int32)
lo=np.zeros(N+1,dtype=np.int32)
pr=np.ones(N+1,dtype=bool)
for i in range(2,isqrt(N)+1):
    if pr[i]:pr[i*i::i]=False
mu[0]=0
for q in np.flatnonzero(pr[2:])+2:
    mu[q::q]*=-1
    if q*q<=N:mu[q*q::q*q]=0
    hi[q::q]=q
    if q<=isqrt(N):
        v=lo[q::q]
        v[v==0]=q
mu[::2]=0
mu[::3]=0
writer=csv.writer(sys.stdout,lineterminator='\n')
writer.writerow('n h run end length S primes D cross residual unmatched_primes repeated_nonroot'.split())
assert mu[32001:64001].sum()==-69
for n in sizes:
    h=round(n**(1/3))
    assert h**3==n
    end=isqrt(3*n*n)
    sites=np.flatnonzero(mu[n+1:end+1])+n+1
    a=mu[sites]
    low=lo[sites]
    high=hi[sites]
    low=np.where(low==0,high,low)
    assert np.array_equal(-mu[sites//low],a) and np.array_equal(-mu[sites//high],a)
    def emit(i,j,k):
        last=end if k=='tail' else sites[j-1]
        length=last-(n if i==0 else sites[i-1])
        t=a[i:j]
        S=int(t.sum())
        parents=sites[i:j]//low[i:j]
        ids,c=np.unique(parents,return_counts=True)
        P=int((parents==1).sum())
        D=int(c@c)
        v=-mu[ids]*c
        assert v.sum()==S
        X=int(2*(v*(np.cumsum(v)-v)).sum())
        assert D+X==S*S and abs(S)<=h
        positive=np.flatnonzero(t==1)
        primes=np.flatnonzero(parents==1)
        matched=min(P,len(positive))
        assert (t[primes[:matched]]+t[positive[:matched]]==0).all()
        assert P-matched<=h
        repeated=ids[(ids>1)&(c>1)]
        if length<=h*h:assert (hi[repeated]==repeated).all()
        writer.writerow([n,h,k,last,length,S,P,D,X,S*S,P-matched,len(repeated)])
    i=k=u=0
    for j,val in enumerate(a,1):
        u+=int(val)
        if abs(u)==h:
            k+=1
            emit(i,j,k)
            i=j
            u=0
    emit(i,len(a),'tail')
