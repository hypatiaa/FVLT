"""Signed cuts across all refresh widths and sorted rematching."""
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

def refresh(n,V,f,pairs):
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
                    pairs.append((i,j,h))
                    w[i]=w[j]=0
                    changed=True
            h*=2
        if not changed: return w

def audit(n):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[int(mu[a]) for a in V]
    pairs=[]
    g=refresh(n,V,f,pairs)
    p=[s-t for s,t in zip(f,g)]
    assert sorted(j for i,k,_ in pairs for j in (i,k))==[i for i,v in enumerate(p) if v]
    assert sum(p)==0
    def K(i,j):return int(3*n*n<2*V[i]*V[j]<=2*n*n)
    def form(a,b):
        pref=list(accumulate(b,initial=0))
        return sum(a)*sum(b)+sum(x*(pref[bisect_right(V,2*n*n//v)]-
            pref[bisect_right(V,3*n*n//(2*v))]) for v,x in zip(V,a))
    W,G,X,R=form(f,f),form(g,g),form(p,g),form(p,p)
    assert W==G+2*X+R

    M=isqrt(3*n*n)
    prefix=list(accumulate(sieve(M+1),initial=0))
    def reading(x):
        lo=max(n+1,3*n*n//(2*x)+1)
        hi=min(M,2*n*n//x)
        return prefix[hi+1]-prefix[lo] if hi>=lo else 0
    plus=[v for v,t in zip(V,p) if t>0]
    minus=[v for v,t in zip(V,p) if t<0]
    assert len(plus)==len(minus)==len(pairs)
    shortest=sum(abs(a-b) for a,b in zip(plus,minus))
    arcs={}
    span=0
    for i,j,h in pairs:
        a,b=sorted((V[i],V[j]))
        span+=b-a
        r=arcs.setdefault(h,{})
        sign=f[i] if V[i]==a else -f[i]
        r[a]=r.get(a,0)+sign
        r[b]=r.get(b,0)-sign
    flux=[0]*(M+1)
    same=0
    for h,r in arcs.items():
        level=0
        for k in range(n+1,M+1):
            level+=r.get(k,0)
            same+=abs(level)
            flux[k]+=level
        assert not level
    raw=total=cost=0
    for k in range(n+1,M):
        raw+=p[bisect_left(V,k)] if mu[k] else 0
        assert raw==flux[k]
        diff=reading(k)-reading(k+1)
        assert abs(diff)<=2
        total+=raw*diff
        cost+=abs(raw*diff)
    assert sum(map(abs,flux))==shortest<=same<=span
    assert total==X+R and abs(total)<=cost<=2*shortest
    assert G-W==R-2*total
    print(n,len(pairs),span,same,shortest,cost,total,R,W,G,sep=',')

print('n,pairs,span,after_within_width,after_all_widths,absolute_cut_readings,mixed,removed_square,full,survivors')
for n in (251,900,2045,4096,10000,50000,200000):audit(n)
