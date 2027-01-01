"""Exact short-run interference by least prime. Redirect stdout to sibling204.csv."""
import numpy as np
from math import isqrt
import csv,sys
from pathlib import Path
sizes=[125,216,1000,1001,8000,64000,64001,512000,1000000,8000000]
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
writer.writerow('n h run end length S P B U R E PR excess clipped'.split())
assert mu[32001:64001].sum()==-69
for n in sizes:
    h=1
    while h**3<n:h+=1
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
        if k=='tail' or length>=h*h:return
        semis=(hi[ids]==ids)&(ids>1)
        assert (c[(ids>1)&~semis]==1).all()
        B=int(c[semis].sum())
        fam=c[semis&(c>=2)]
        R=int(fam.sum())
        E=int(fam@(fam-1))
        U=S+P-B
        assert 2*isqrt(n)*E<=length*R
        assert E-P*R+P*P+P*R-2*P*B+B*B-E+2*(B-P)*U+U*U==h*h
        clipped=int((fam*np.maximum(fam-1-P,0)).sum())
        assert clipped==E-int((fam*np.minimum(fam-1,P)).sum())
        assert clipped>=max(0,E-P*R)
        writer.writerow([n,h,k,last,length,S,P,B,U,R,E,P*R,max(0,E-P*R),clipped])
    i=k=u=0
    for j,val in enumerate(a,1):
        u+=int(val)
        if abs(u)==h:
            k+=1
            emit(i,j,k)
            i=j
            u=0
    emit(i,len(a),'tail')
