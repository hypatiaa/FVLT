"""Exact physical folds versus numerical sharp Fourier sums."""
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
    from collections import Counter
    mult=Counter(a*b for a in V for b in V)
    assert sum(mult.values())==len(V)**2
    pref=[list(accumulate(y,initial=0)) for y in (f,p,g)]
    def at(j):
        ans=[0]*4
        for r in (0,1,2):
            a=cut((6*r-1)*q-6*j)
            b=cut((6*r+1)*q-6*j)
            if b<=n*n or a>=3*n*n:continue
            for i,x in enumerate(V):
                lo=bisect_right(V,a//x)
                hi=bisect_right(V,b//x)
                u,v,w=[t[hi]-t[lo] for t in pref]
                ans[0]+=f[i]*u
                ans[1]+=p[i]*u
                ans[2]+=p[i]*v
                ans[3]+=g[i]*w
        y=[F(t) for t in ans]
        y[0]-=F(sum(f)**2,3)
        y[3]-=F(sum(g)**2,3)
        assert y[3]==y[0]-2*y[1]+y[2]
        return y
    vals=[at(j) for j in range(q)]
    main=F(4*sum(f)**2,3)
    assert vals[0]==[W-main,X+R,R,G-main]
    from math import pi,sqrt,log,fsum
    import cmath
    D=sum(map(abs,g))
    phases=[((4*log(x/n)-log(3))/(6*log(16/9)),v) for x,v in zip(V,g) if v]
    chi=(0,1,1,0,-1,-1)
    coeff={}
    for k in range(1,n+1):
        if k%3==0:continue
        z=sum(v*cmath.exp(2j*pi*k*t) for t,v in phases)
        coeff[k]=sqrt(3)/pi*chi[k%6]*z*z/k
    cur=[row[3] for row in vals]
    d=1
    while True:
        modes=[k for k in coeff if k%d==0]
        def poly(j):
            return fsum((coeff[k]*cmath.exp(2j*pi*k*j/q)).real for k in modes)
        est=[poly(j) for j in range(len(cur))]
        peak=max(abs(float(a)-b) for a,b in zip(cur,est))
        assert peak<=3*D+1e-7
        digit=fsum(coeff[k].real for k in modes if k%(2*d))
        print(n,D,d,len(cur),len(modes),main,cur[0],format(est[0],'.7f'),
              format(digit,'.7f'),format(peak,'.7f'),
              format(fsum(abs(coeff[k]) for k in modes),'.7f'),sep=',')
        if d==q:break
        l=len(cur)//2
        cur=[(a+b)/2 for a,b in zip(cur[:l],cur[l:])]
        assert abs(est[0]-digit-fsum(coeff[k].real for k in modes if not k%(2*d)))<1e-7
        d*=2

print('n,D,q,offsets,modes,constant,centered_exact,sharp_zero,digit_zero,peak_error,absolute_envelope')
for n in (251,900,2045):audit(n)
