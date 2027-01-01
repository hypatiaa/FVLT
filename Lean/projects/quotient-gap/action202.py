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
writer.writerow('n h run end occupied S least1 least5 greatest1 greatest5 site1 site5 unmatched_prime_site unmatched_action_site unmatched_local'.split())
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
    width=1
    while (width+1)**10<=n**3:width+=1
    def emit(i,j,k):
        z=sites[i:j]
        t=a[i:j]
        S=int(t.sum())
        row=[n,h,k,int(z[-1]) if len(z) else end,len(z),S]
        for labels in (low[i:j],high[i:j],z):
            A=int(t[labels%6==1].sum())
            row.extend([A,S-A])
        for labels in (low[i:j],low[i:j]%6,low[i:j].astype(np.int64)+((z-n-1)//width)*N):
            idx=np.argsort(labels*6+z%6)
            keys=(labels*6+z%6)[idx]
            groups=np.flatnonzero(np.r_[True,np.diff(keys)!=0])
            left=int(abs(np.add.reduceat(t[idx].astype(np.int64),groups)).sum()) if len(z) else 0
            assert abs(S)<=left<=len(t) and (len(t)-left)%2==0
            row.append(left)
        writer.writerow(row)
    i=k=u=0
    for j,val in enumerate(a,1):
        u+=int(val)
        if abs(u)==h:
            k+=1
            emit(i,j,k)
            i=j
            u=0
    emit(i,len(a),'tail')
