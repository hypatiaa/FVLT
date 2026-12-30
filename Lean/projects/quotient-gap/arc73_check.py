"""Balanced matching arcs on the fixed clock. Sieve and balanced assignment as in GainBand."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,gcd
from bisect import bisect_left,bisect_right
from itertools import accumulate
import sys
import numpy as np
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'grid_check.py').exists() else here.parent/'SmallGrid'))
from grid_check import sieve

def refresh(n,V,f):
    w=f.copy()
    while True:
        active=[i for i,x in enumerate(w) if x]
        if len(active)<2: return w
        gap={i:min(V[i]-V[active[j-1]] if j else n,
                   V[active[j+1]]-V[i] if j+1<len(active) else n)
             for j,i in enumerate(active)}
        changed=False
        h=1
        while h<max(gap.values()):
            for i,d in gap.items():
                if not w[i] or not h<d<=2*h: continue
                a=V[i]
                choices=(j for j in range(bisect_left(V,a-2*h),bisect_right(V,a+2*h)) if w[j]==-w[i])
                j=min(choices,key=lambda k:(abs(V[k]-a),k),default=None)
                if j is not None:
                    assert w[i]*w[j]==-1
                    w[i]=w[j]=0
                    changed=True
            h*=2
        if not changed: return w

def assign(n,V,W,H):
    Q=F(16,9)
    order=[]
    for idx,a in enumerate(V):
        z=F(a**4,3*n**4)
        i=next(i for i in (-2,-1,0,1) if z<Q**(i+1))
        r=z/Q**i
        assert 1<r<Q and r*r!=Q
        order.append((min(r,Q/r),idx,i,1 if r*r<Q else -1))
    order.sort()
    assert len(set(o[0] for o in order))==len(V)
    D=len(V)
    d=3*H
    q=1<<(8*H*((D+H-1)//H)-1).bit_length()
    J=[0]*D
    Y=np.zeros((2,d),dtype=np.int64)
    W=np.array(W,dtype=np.int64)
    t=np.arange(d)[:,None]
    for start in range(0,D,H):
        part=order[start:start+H]
        idx=np.array([o[1] for o in part])
        sign=np.array([o[3] for o in part])
        ticks=np.array([o[2]+int(o[3]<0) for o in part])*q
        base=4*start+1+np.arange(len(part))
        proposed=ticks+(base+t)*sign
        weights=W[:,idx]
        dots=sum(Y[i,proposed%d]@weights[i] for i in range(2))
        j=int(dots.argmin())
        assert d*int(dots[j])<=int(Y.sum(axis=1)@weights.sum(axis=1))
        for i in range(2):
            np.add.at(Y[i],proposed[j]%d,weights[i])
        for v,k in zip(idx,proposed[j]): J[v]=int(k)
    assert J==sorted(set(J)) and 2*3*q>=W.size
    assert d*int((Y*Y).sum())-int((Y.sum(axis=1)**2).sum())<=2*d*int((W*W).sum())
    return q,J


def fold(t,d,N):
    r=N//d
    k=min(t%d,(-t)%d)
    if r==1: return F(2*(6*k<d)+(6*k==d),2)
    b=2*(3*k<d)+(3*k==d)
    assert r%6 in (2,4)
    return F(2*(r//3)+b if r%6==2 else 2*(r//3+1)-b,2*r)




from collections import Counter
from functools import lru_cache
def audit(n,mode):
    mu=sieve(isqrt(3*n*n))
    A=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in A]
    g=refresh(n,A,f)
    q,J=assign(n,A,[f,g],1<<((n.bit_length()-1)//2))
    V=[(a,j,z) for a,j,z in zip(A,J,f if mode=='full' else g) if z]
    if len(V)%2: V.append((0,0,0))
    D=len(V)
    N=6*q
    def edge(i,j): return min(i,j),max(i,j)
    def score(e):
        a,_,s=V[e[0]]; b,_,t=V[e[1]]
        return s*t*(1+int(3*n*n<2*a*b<=4*n*n))
    @lru_cache(None)
    def bands(e):
        _,i,s=V[e[0]]; _,j,t=V[e[1]]
        prev=F(1,3); d=3; out=[4*prev*s*t]
        while d<=N:
            P=fold(i+j,d,N)
            out.append((P-prev)*s*t)
            prev=P
            d*=2
        assert sum(out)==score(e) and sum(map(abs,out[1:]))<=1
        return out
    def valid(E): return sorted(t for e in E for t in e)==list(range(D))
    rounds=[[(i,D-1)]+[edge((i+j)%(D-1),(i-j)%(D-1)) for j in range(1,D//2)] for i in range(D-1)]
    assert all(valid(E) for E in rounds)
    allpairs=Counter(e for E in rounds for e in E)
    assert len(allpairs)==D*(D-1)//2 and all(v==1 for v in allpairs.values())
    values=[sum(map(score,E)) for E in rounds]
    mean=F(sum(values),D-1)
    diag=sum(score((i,i)) for i in range(D))
    W=diag+2*sum(values)
    raw=Counter(); law=Counter(); repaired=Counter()
    maxedits=0
    def record(E,p):
        nonlocal maxedits
        assert abs(sum(map(score,E))-mean)<=4
        used=set(); fixed=[]; pending=[]
        for i,j in E:
            raw[edge(i,j)]+=p
            if j in used: pending.append(i)
            else: fixed.append(edge(i,j)); used.add(j)
        left={i for i,j in E}
        missing=sorted(set(range(D))-left-used)
        assert len(pending)==len(missing)<=2
        maxedits=max(maxedits,len(pending))
        fixed.extend(edge(i,j) for i,j in zip(pending,missing))
        assert valid(fixed)
        S=sum(map(score,fixed))
        assert abs(S-mean)<=12
        law[S]+=p
        for e in fixed: repaired[e]+=p
    lo=[]; hi=[]
    for i,w in enumerate(values):
        if w==mean: record(rounds[i],F(1,D-1))
        elif w<mean: lo.append([i,F(mean-w,D-1)])
        else: hi.append([i,F(w-mean,D-1)])
    def partner(E): return {a:b for x,y in E for a,b in [(x,y),(y,x)]}
    while lo and hi:
        i,u=lo[-1]; j,v=hi[-1]
        mass=min(u,v)
        lo[-1][1]-=mass; hi[-1][1]-=mass
        if u==mass:lo.pop()
        if v==mass:hi.pop()
        a,b=values[i],values[j]
        P=mass/(mean-a)+mass/(b-mean)
        x,y=partner(rounds[i]),partner(rounds[j])
        rem=set(range(D)); pairs=[]
        while rem:
            h=min(rem)
            while h in rem:
                rem.remove(h); rem.remove(x[h])
                pairs.append(((h,x[h]),(h,y[h])))
                h=x[y[h]]
        dif=[score(B)-score(A) for A,B in pairs]
        T=b-a; L=len(dif)
        assert sum(dif)==T and len({e[1] for _,e in pairs})==L
        pref=list(accumulate(dif,initial=0))
        # Rotate the starting point to a prefix maximum. All earlier sums are <= 0.
        rot=pref.index(max(pref))%L
        pairs=pairs[rot:]+pairs[:rot]
        dif=dif[rot:]+dif[:rot]
        twice=list(accumulate(dif*2,initial=0))
        assert max(twice[:L+1])==T
        hit=[0]
        for h in range(1,2*T+1):
            t=hit[-1]
            while twice[t]<h:t+=1
            assert twice[t]-h<=3
            hit.append(t)
        assert all(hit[h+T]==hit[h]+L for h in range(1,T+1))
        l=int(mean-a); frac=mean-a-l
        for length,prob in [(l,1-frac),(l+1,frac)]:
            if not prob:continue
            for h in range(1,T+1):
                arc={k%L for k in range(hit[h],hit[h+length])}
                record([pair[int(k in arc)] for k,pair in enumerate(pairs)],P*prob/T)
    assert not lo and not hi and sum(law.values())==1
    assert all(raw[e]==F(1,D-1) for e in allpairs)
    assert sum(abs(repaired[e]-raw[e]) for e in allpairs)<=4
    err=[F(0)]*len(bands((0,0)))
    for e in allpairs:
        t=repaired[e]-raw[e]
        if t:
            for k,w in enumerate(bands(e)):err[k]+=t*w
    assert sum(map(abs,err[1:]))<=4 and abs(err[0])<=F(16,3)
    assert sum(err)==sum(s*p for s,p in law.items())-mean
    print(n,mode,D,diag,W,mean,min(values),max(values),min(law),max(law),maxedits,
        float(sum(abs(repaired[e]-raw[e]) for e in allpairs)),float(sum(map(abs,err[1:]))),float(sum(err)),sep=',')

print('n,mode,D_even,diag,W,mean,raw_min,raw_max,balanced_min,balanced_max,max_edits,marginal_l1,period_l1,score_bias')
for n in (40,100,400,900):
    for mode in ('full','refresh'):audit(n,mode)
