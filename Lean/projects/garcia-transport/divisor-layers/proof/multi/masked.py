"""Masked corner prediction. Data are deterministic and share the arithmetic weights."""
from math import prod, gcd, sqrt
from itertools import combinations
from collections import Counter
import numpy as np, json
N=2**22
lp=np.zeros(N+1,dtype=np.int32)
w=np.ones(N+1)
for p in range(2,N+1):
    if lp[p]: continue
    lp[p::p]=p
    w[p::p]*=-p/(p+1)
    w[p*p::p*p]=0
w[::2]=w[::3]=0
def factors(n):
    while n>1:
        p=int(lp[n]); yield p; n//=p
def subsets(f):
    for k in range(len(f)+1):
        for s in combinations(f,k): yield s
# Precompute only common smaller strides. Direct summation for large ones.
prefix={}
v=w/np.maximum(1,np.arange(N+1))
def multiple(n,g):
    if g>=n:return 0.
    if g>=5000:
        a=slice((n//(2*g)+1)*g,n,g)
        return 2*w[a].sum()/n-v[a].sum()
    if g not in prefix:
        prefix[g]=np.cumsum(w[::g]),np.cumsum(v[::g])
    s,t=prefix[g];lo=n//(2*g);hi=(n-1)//g
    return 2*(s[hi]-s[lo])/n-(t[hi]-t[lo])
def wire(n,f):
    return w[n]*sum((-1)**len(s)*multiple(n,prod(s)) for s in subsets(f))
def direct(n,f):
    a=np.arange(n//2+1,n)
    a=a[np.gcd(a,prod(f))==1]
    return w[n]*np.sum(w[a]*(2/n-1/a))
def forecast(n,f,k):
    # No call to the fully restricted wire.
    qs=f[:k];base=f[k:]
    vals=[(-1)**(k-len(s)+1)*wire(n,base+s) for s in subsets(qs) if len(s)<k]
    assert len(vals)==2**k-1
    return sum(vals)
def plan(n,f):
    k=1
    while prod(f[:k])**2<n:k+=1
    return k
def predict(n,f):
    k=plan(n,f);qs=f[:k];P=prod(qs);p=n//P
    head=forecast(n,f,1)
    face=forecast(n,f,k)
    tail=(-1)**k*prod(q/(q+1)**2 for q in qs)*wire(p,f)
    full=forecast(n,f,len(f))
    old=head-f[0]/(f[0]+1)**2*wire(n//f[0],f[1:])
    return [n,k,P,head,face,face+tail,full,old,tail]
def score(X):
    rows=[]
    for n in range(X//2+1,X+1):
        if not w[n] or int(lp[n])**2>n:continue
        f=tuple(factors(n))
        if f[-1]<=19:continue
        rows.append((n,f))
    preds=np.array([predict(n,f) for n,f in rows])
    target=np.array([wire(n,f) for n,f in rows])
    ids=np.linspace(0,len(rows)-1,5,dtype=int)
    check=max(abs(direct(*rows[i])-target[i]) for i in ids)
    assert check<1e-12
    n,k,P,head,face,exact,full,old,tail=preds.T
    assert max(abs(exact-target))<1e-12 and max(abs(full-target))<1e-12
    def mse(z):return float(np.sum((z-target)**2)/sum(target**2))
    assert np.all(abs(target-face)<=1/P+1e-12)
    return dict(X=X,count=len(rows),directions=dict(Counter(map(int,k))),
      head_mse=mse(head),faces_mse=mse(face),old_mse=mse(old),
      shuffled_faces_mse=mse(np.random.default_rng(900).permutation(face)),
      L1_error=float(sum(abs(target-face))),price=float(sum(1/P)),
      budget=2*(sqrt(X)-sqrt(X//2)),max_corrected=float(max(abs(exact-target))),
      max_full=float(max(abs(full-target))),max_direct=float(check))
if __name__=='__main__':
    f=(31,29,23);n=prod(f)
    print(json.dumps(dict(example=predict(n,f),direct=float(direct(n,f)),
      bands=[score(2**i) for i in range(16,23)]),indent=2))

