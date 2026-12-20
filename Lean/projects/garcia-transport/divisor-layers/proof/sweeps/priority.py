"""Geometry first. Scores use shared inner arithmetic, not independent targets."""
import numpy as np,json
from math import isqrt,gcd,prod
from itertools import combinations
from collections import defaultdict,Counter
N=2**22
lp=np.zeros(N+1,dtype=np.int32)
support=np.ones(N+1,dtype=bool)
for p in range(2,N+1):
    if lp[p]:continue
    lp[p::p]=p
    support[p*p::p*p]=False
    if p<=19:support[p::p]=False
def factors(n):
    while n>1:
        p=int(lp[n]);yield p;n//=p
def plan(X):
    t=isqrt(X); U=10**9
    cap=19*t*U
    pop={int(n):tuple(factors(int(n))) for n in np.flatnonzero(support[X//2+1:X+1])+X//2+1}
    rows=defaultdict(list);targets=defaultdict(list)
    for n,f in pop.items():
        d=n//f[0]
        if d>=f[0]:continue
        rows[d].append(n)
        for p in f[1:]:targets[d//p].append((n,p))
    used=set();cost=0;steps=[];pairs=[]
    def ceil(a,b):return (a+b-1)//b
    # Sweep first by factor balance, then relax it. The final pass also widens the gap.
    for name,scale,width in [('shared',X,8),('balanced',4,1),('8',8,1),('16',16,1),('32',32,1),('all',X,1),('wide',X,8)]:
        old=len(pairs)
        for d in sorted(targets,reverse=True):
            if name=="shared" and d==1:continue
            row=rows[d];j=0
            for m,p in targets[d]:
                if m in used or (scale*p)**2<X:continue
                while j<len(row) and (row[j] in used or row[j]<m-width*t):j+=1
                if j==len(row):break
                n=row[j]
                if n>m+width*t:continue
                r=n//d;q=m//(d*p)
                fee=ceil(3*abs(m-n)*U,max(m,n))+ceil(U,r)+ceil(3*U,p)
                if cost+fee>cap:continue
                assert n!=m and d<r and d*p<q and gcd(d,p)==1
                used.update((n,m));pairs.append((n,m,d,p));cost+=fee;j+=1
        steps.append([name,len(pairs)-old,len(pop)-len(used),cost/U/t])
    assert len(used)==len(pairs)*2
    counts=Counter(map(len,pop.values()))
    left=Counter(len(f) for n,f in pop.items() if n not in used)
    floor=abs(sum((-1)**k*v for k,v in counts.items()))
    return dict(X=X,count=len(pop),ranks=dict(counts),unmatched=dict(left),imbalance=floor,
                sweeps=steps,shared=sum(d>1 for _,_,d,_ in pairs)),pairs
plans=[plan(2**i) for i in range(16,23)]
# Scores only after pair lists are frozen.
w=np.ones(N+1)
for p in range(2,N+1):
    if lp[p]==p:
        w[p::p]*=-p/(p+1);w[p*p::p*p]=0
w[::2]=w[::3]=0
v=w/np.maximum(1,np.arange(N+1))
def score(meta,pairs):
    req=defaultdict(list)
    for j,(n,m,d,p) in enumerate(pairs):
        for pos,x,g in [(2*j,n,d),(2*j+1,m,d*p)]:
            f=list(factors(g))
            for k in range(len(f)+1):
                for a in combinations(f,k):req[prod(a)].append((pos,x,(-1)**k))
    z=np.zeros(len(pairs)*2)
    for g,items in req.items():
        s=np.cumsum(w[::g]);b=np.cumsum(v[::g])
        for pos,x,sign in items:
            l=x//(2*g);h=(x-1)//g
            z[pos]+=sign*w[x]*(2*(s[h]-s[l])/x-(b[h]-b[l]))
    a,b=z[::2],z[1::2]
    for label,idx in [('all',np.ones(len(a),bool)),('shared',np.array([d>1 for _,_,d,_ in pairs],bool))]:
        aa,bb=a[idx],b[idx]
        if len(aa):
            meta[label]=dict(pairs=len(aa),L1=float(abs(aa+bb).sum()/(abs(aa)+abs(bb)).sum()),
              relative_MSE=float(sum((aa+bb)**2)/sum(bb**2)),
              shuffled_MSE=float(sum((np.random.default_rng(900).permutation(aa)+bb)**2)/sum(bb**2)))
    return meta
print(json.dumps([score(*plan) for plan in plans],indent=2))
