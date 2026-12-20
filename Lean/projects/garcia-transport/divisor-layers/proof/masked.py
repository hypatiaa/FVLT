"""Deterministic masked prediction, no neural encoder. Python + numpy."""
import json
import numpy as np
from math import gcd, sqrt
from functools import cache
N=32768
Y=19
mu=np.ones(N+1,dtype=int)
w=np.ones(N+1)
lp=np.zeros(N+1,dtype=int)
label=np.arange(N+1)
for p in range(2,N+1):
    if lp[p]:continue
    lp[p::p]=p
    mu[p::p]*=-1
    mu[p*p::p*p]=0
    w[p::p]*=p/(p+1)
    if p<=Y:label[p::p]//=p
w*=mu
w[::2]=w[::3]=0
active=np.flatnonzero(w)
def wire(n,m):
    a=active[active.searchsorted(n//2+1):active.searchsorted(n)]
    a=a[np.gcd(a,m)==1]
    return float(np.sum(w[n]*w[a]*(2/n-1/a)))
@cache
def predict(n):
    q=int(lp[n])
    if n==1 or n//q>=q:
        z=wire(n,n)
        return z,0,0,z,0
    p=n//q
    old,_,_,seed,d=predict(p)
    g=q/(q+1)**2
    head=wire(n,p)
    return head-g*old,g*old,head,-g*seed,d+1
def band(X):
    ns=[int(n) for n in active if X//2<n<=X]
    labs,inv=np.unique(label[ns],return_inverse=True)
    inv=inv.reshape(-1)
    # Only the lower parent and factor metadata enter the signed mass feature.
    def feature(n):
        q=int(lp[n])
        return q/(q+1)**2*predict(n//q)[0] if n//q<q else 0
    C=np.bincount(inv,weights=[feature(n) for n in ns])
    H=np.bincount(inv,weights=mu[ns])
    return ns,C,H
train=[band(x) for x in (512,1024,2048)]
c,h=[np.concatenate(t) for t in list(zip(*train))[1:]]
beta=float(c@h/(c@c))
out=dict(y=Y,train=[512,1024,2048],beta=beta,tests=[])
for X in (4096,8192,16384,32768):
    ns,C,H=band(X)
    rows=[(n,*predict(n)) for n in ns if predict(n)[4]>0]
    # score after freezing predictions
    targets=np.array([wire(t[0],t[0]) for t in rows])
    n,z,corr,head,seed,d=np.array(rows).T
    assert max(abs(z-targets))<1e-14
    assert sum(abs(C))<=2.4*(sqrt(X)-sqrt(X//2))
    out['tests'].append(dict(X=X,orders=len(C),lifted=len(rows),nested=int(sum(d>=2)),
        max_error=float(max(abs(z-targets))),head_max_error=float(max(abs(head-targets))),
        product_max_error=float(max(abs(seed-targets))),correction_L1=float(sum(abs(C))),
        zero_feature_nonzero_mass=int(sum((C==0)&(H!=0))),
        relative_squared_error=float(sum((H-beta*C)**2)/sum(H**2)),mass=int(sum(H))))
print(json.dumps(out,indent=2))
