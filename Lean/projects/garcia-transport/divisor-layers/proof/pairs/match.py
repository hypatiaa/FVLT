"""Masked core prediction. Data are deterministic and share the arithmetic weights."""
from math import prod, gcd, sqrt
from itertools import combinations
from collections import Counter
import numpy as np, json
N=2**24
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
from math import isqrt
from collections import defaultdict
def core(b,s):
    return sum((-1)**len(u)*multiple(b,prod(u)) for u in subsets(s))

# Freeze all predictions before requesting any filtered core.
multiple(N,1)
S,T=prefix[1]
def latent(b,r):
    lo=b//(2*r); hi=(b-1)//r
    if hi<=lo:return 0.
    return 2*r/b*(S[hi]-S[lo])-(T[hi]-T[lo])
def recover(b,r,f):
    if not f:return latent(b,r)
    q=f[0]; val=0.; gain=1.
    while r<b:
        val+=gain*recover(b,r,f[1:])
        r*=q;gain/=q+1
    return val
def score(X):
    blocks=defaultdict(float); count=0
    for n in range(X//2+1,X+1):
        if not w[n] or int(lp[n])**2>n:continue
        f=tuple(factors(n))
        if f[-1]<=19:continue
        count+=1
        k=plan(n,f)
        for s in subsets(f):
            j=prod(s)
            if j>isqrt(X) or all(q in s for q in f[:k]):continue
            p=n//j;t=isqrt(p);b=t*t+t*(p>=t*t+t)
            blocks[s,b]+=w[n]/prod(q+1 for q in s)
    pred=np.array([recover(b,1,s) for s,b in blocks])
    base=np.array([latent(b,1) for s,b in blocks])
    target=np.array([core(b,s) for s,b in blocks])
    err=max(abs(pred-target)); assert err<1e-11
    a=np.array(list(blocks.values())); z=target*a
    mask=np.array([bool(s) for s,b in blocks])
    # Conditional permutation mean and exact variance of a random matching.
    idx=np.flatnonzero(~mask)
    assert np.all(np.diff([b for s,b in blocks if not s])>0)
    def control(width):
        mean=var=0.
        for i in range(0,len(idx),width):
            m=idx[i:i+width]
            a0=a[m]; c=target[m]
            mean+=float(sum(a0)*np.mean(c))
            if len(m)>1:var+=sum((a0-a0.mean())**2)*sum((c-c.mean())**2)/(len(m)-1)
        sd=sqrt(var); actual=float(a[idx]@target[idx])
        return dict(actual=actual,permutation_mean=mean,permutation_sd=sd,
            standard_units=(actual-mean)/sd if sd else None)
    return dict(X=X,unfiltered={str(width):control(width) for width in [len(idx),128,32,8,2]})
print(json.dumps([score(2**i) for i in range(16,25)],indent=2))
