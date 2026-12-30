"""Exact refresh checks. Run beside contact_check.py and grid_check.py."""
from pathlib import Path
from math import isqrt,gcd
from bisect import bisect_left,bisect_right
from itertools import accumulate
from collections import defaultdict
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'contact_check.py').exists() else here.parent/'FirstContact'))
from contact_check import sieve,ratio2048

def run(n,V,f,mode,k=0,m=0):
    N=n*n
    D=len(V)
    assert V==sorted(set(V)) and n<V[0] and V[-1]**2<=3*N
    cuts=[(bisect_right(V,3*N//(2*a)),bisect_right(V,2*N//a)) for a in V]
    def form(w):
        p=list(accumulate(w,initial=0))
        return p[-1]**2+sum(x*(p[j]-p[i]) for x,(i,j) in zip(w,cuts))
    w=f.copy()
    W=form(w)
    epochs=0
    span=0
    depth=[0]*D
    scales=defaultdict(list)
    active=list(range(D))
    while len(active)>=2:
        buckets=defaultdict(list)
        for p,i in enumerate(active):
            d=min(V[i]-V[active[p-1]] if p else n,
                  V[active[p+1]]-V[i] if p+1<len(active) else n)
            buckets[1<<((d-1).bit_length()-1)].append(i)
        count=0
        for h in sorted(buckets):
            for i in buckets[h]:
                if not w[i]: continue
                a=V[i]
                left=bisect_left(V,a-2*h)
                right=bisect_right(V,a+2*h)
                choices=(j for j in range(left,right) if w[j]==-w[i])
                j=min(choices,key=lambda j:(abs(V[j]-a),j),default=None)
                if j is None: continue
                length=abs(V[j]-a)
                assert h<length<=2*h and w[i] and w[i]==-w[j]
                scales[h].append((a,length))
                w[i]=w[j]=0
                span+=length
                depth[min(i,j)]+=1
                depth[max(i,j)]-=1
                count+=1
        if not count: break
        if mode=='selected':
            assert epochs<=k
            assert count==(4*5**(k-epochs-1) if epochs<k else 1)
        epochs+=1
        active=[i for i in active if w[i]]
    for h,pairs in scales.items():
        anchors=sorted(a for a,_ in pairs)
        assert all(y-x>h for x,y in zip(anchors,anchors[1:]))
        assert sum(l for _,l in pairs)<=4*n
    dep=list(accumulate(depth))
    assert span==sum(z*(b-a) for z,a,b in zip(dep,V,V[1:]))
    G=form(w)
    assert sum(f)==sum(w) and abs(W-G)<=8*span
    if mode=='selected':
        assert epochs==k+1 and G==-m*m and sum(f)==0
        assert 5*abs(W-G)>=m*(k+1) and 1000*span>=n*(3*k+4)
    print(mode,n,k,m,D,epochs,len(scales),max(dep),span,len(active),W,G,W-G,sep=',')

def selected(k):
    step=3072
    n=200*5**k*step
    mu=sieve(isqrt(2*n)+1)
    primes=[p for p in range(5,len(mu)) if mu[p] and all(p%d for d in range(2,isqrt(p)+1))]
    def sign(x):
        if gcd(x,6)!=1: return 0
        s=1
        for p in primes:
            if p*p>x: break
            if x%p==0:
                x//=p
                if x%p==0: return 0
                s=-s
        return -s if x>1 else s
    f=[1,-1]
    for _ in range(k): f=[t for s in f for t in (s,s,-s,1,-1)]
    V=[]
    for i,s in enumerate(f):
        a=104*n//100+i*step
        V.append(next(x for x in range(a,a+step//32) if sign(x)==s))
    m=n//100000
    def take(a,b,s):
        out=[]
        for x in range(a,b+1):
            if sign(x)==s: out.append(x)
            if len(out)==m: break
        return out
    neg=take(124*n//100+1,125*n//100-1,-1)
    pos=[]
    for l,r,z in zip(V,V[1:],accumulate(f)):
        if 10*z<k+1: continue
        pos.extend(take(3*n*n//(2*r)+1,3*n*n//(2*l),1))
        if len(pos)>=m: break
    pos=sorted(pos[:m])
    assert len(neg)==len(pos)==m and m>=2
    run(n,V+neg+pos,f+[-1]*m+[1]*m,'selected',k,m)

if __name__=='__main__':
    print('mode,n,k,m,D,refreshes,scales,maxDepth,span,remaining,W,G,delta')
    for n in [10000,100000,200000,500000,1000000]:
        mu=sieve(isqrt(3*n*n))
        V=[x for x in range(n+1,len(mu)) if mu[x]]
        f=[mu[x] for x in V]
        run(n,V,f,'full')
        if n>=100000:
            g=ratio2048(n,V,f)
            run(n,[x for x,s in zip(V,g) if s],[s for s in g if s],'ratio')
    for k in range(1,5): selected(k)
