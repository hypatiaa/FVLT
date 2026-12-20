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
from math import isqrt
from collections import defaultdict
def core(b,s):
    return sum((-1)**len(u)*multiple(b,prod(u)) for u in subsets(s))
def score(X):
    K=isqrt(X)
    rows=[]; blocks=defaultdict(float); signs=Counter(); by_order=Counter(); by_rank=Counter()
    for n in range(X//2+1,X+1):
        if not w[n] or int(lp[n])**2>n:continue
        f=tuple(factors(n))
        if f[-1]<=19:continue
        k=plan(n,f)
        z=y=tail=0.
        for s in subsets(f):
            if all(q in s for q in f[:k]): continue
            j=prod(s); p=n//j
            coef=(-1)**len(s)*prod(q/(q+1)**2 for q in s)*w[p]
            assert abs(coef-w[n]*prod(1/(q+1) for q in s))<1e-14
            if j>K:
                tail+=abs(coef*core(p,s))
                continue
            t=isqrt(p); b=t*t+t*(p>=t*t+t)
            assert 1<=b<=p and (p-b)**2<=p
            blocks[j,b]+=coef
            signs[len(f),int(np.sign(coef))]+=1
            term=coef*core(b,s); z+=term
            by_order[len(s)]+=term; by_rank[len(f)]+=term
            y+=coef*core(p,s)
        rows.append((n,f,k,z,y,tail))
    # Only now reveal the proper-face forecast.
    target=np.array([forecast(n,f,k) for n,f,k,*_ in rows])
    Z,Y,A=np.array([r[3:] for r in rows]).T
    assert np.all(abs(Y-target)<=A+1e-12)
    assert sum(A)<=X/K and sum(abs(Z-Y))<=24*sqrt(X)
    values=np.array([core(b,tuple(factors(j))) for j,b in blocks])
    weights=np.array(list(blocks.values()))
    assert abs(values@weights-sum(Z))<1e-10
    rng=np.random.default_rng(900)
    # Shuffle anchor values only inside each j, keeping gains and population fixed.
    groups=defaultdict(list)
    for i,(j,b) in enumerate(blocks): groups[j].append(i)
    null=np.zeros(100)
    for ids in groups.values():
        a=values[ids]; c=weights[ids]
        for r in range(100):null[r]+=rng.permutation(a)@c
    return dict(X=X,n=len(rows),K=K,blocks=len(blocks),signs={str(k):v for k,v in signs.items()},
       by_order=by_order,by_rank=by_rank,signed=sum(target),absolute=sum(abs(target)),predicted=sum(Z),
       block_absolute=sum(abs(values*weights)),large_absolute=sum(A),freeze_absolute=sum(abs(Z-Y)),
       relative_mse=sum((Z-target)**2)/sum(target**2),within_j_permuted_signed_rms=sqrt(np.mean(null**2)))
print(json.dumps([score(2**i) for i in range(16,23)],indent=2))
