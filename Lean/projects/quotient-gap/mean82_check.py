"""Exact translated mixed readings on a dyadic grid."""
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

    q=256
    # For t = log_(4/3)((xy)^2/(3n^4)), compare t to k/q
    # by taking q-th powers. Cache the integer product cutoffs.
    from functools import lru_cache
    @lru_cache(None)
    def cut(k):
        a=(3*n**4)**q
        b=1
        if k>=0:
            a*=4**k
            b*=3**k
        else:
            a*=3**(-k)
            b*=4**(-k)
        lo,hi=0,3*n*n+1
        while hi-lo>1:
            mid=(lo+hi)//2
            v=b*mid**(2*q)
            assert v!=a or mid%2==0 or mid%3==0
            if v<=a:lo=mid
            else:hi=mid
        return lo
    pref=list(accumulate(f,initial=0))
    rows=[(x,z) for x,z in zip(V,p) if z]
    def at(j):
        ans=0
        for r in (0,1,2):
            a=cut((6*r-1)*q-6*j)
            b=cut((6*r+1)*q-6*j)
            if b<=n*n or a>=3*n*n:continue
            ans+=sum(z*(pref[bisect_right(V,b//x)]-
                        pref[bisect_right(V,a//x)]) for x,z in rows)
        return F(ans)
    vals=[at(j) for j in range(q)]
    assert vals[0]==X+R
    def energy(x):return sum(v*v for v in x)/len(x)
    cur=vals
    peak=list(map(abs,cur))
    E=energy(cur)
    j=0
    while len(cur)>1:
        l=len(cur)//2
        nex=[(x+y)/2 for x,y in zip(cur[:l],cur[l:])]
        d=[x-nex[i%l] for i,x in enumerate(cur)]
        assert energy(cur)==energy(nex)+energy(d)
        print(n,j,q,len(rows),vals[0],max(map(abs,vals)),E,cur[0],d[0],energy(d),energy(nex),sep=',')
        peak=[max(x,abs(nex[i%l])) for i,x in enumerate(peak)]
        cur=nex
        j+=1
    assert energy(peak)<=4*E

print('n,depth,grid,endpoints,zero_shift,max_abs,initial_mean_square,fold_at_zero,digit_at_zero,digit_energy,next_energy')
for n in (251,900,2045):audit(n)
