"""Numerical stability at exponent 5/6 with exact integer form and prefix checks."""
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
    def form(a,b):
        pref=list(accumulate(b,initial=0))
        return sum(a)*sum(b)+sum(x*(pref[bisect_right(V,2*n*n//v)]-
            pref[bisect_right(V,3*n*n//(2*v))]) for v,x in zip(V,a))
    W,G,X,R=form(f,f),form(g,g),form(p,g),form(p,p)
    assert W==G+2*X+R

    from math import pi,log,sqrt,fsum
    import cmath
    L=list(accumulate(p))
    assert not L[-1] and max(map(abs,L),default=0)<=4*n.bit_length()
    phases=[(4*log(x/n)-log(3))/(6*log(16/9)) for x in V]
    chi=(0,1,1,0,-1,-1)
    K=int(n**(5/6))
    while (K+1)**6<=n**5:K+=1
    while K**6>n**5:K-=1
    assert K**6<=n**5<(K+1)**6
    A=B=change=real=full=0.
    for k in range(1,K+1):
        c=[cmath.exp(2j*pi*k*t) for t in phases]
        def dot(v):return sum(x*y for x,y in zip(v,c))
        h,r,z=map(dot,(f,p,g))
        assert abs(h-r-z)<1e-7
        A+=abs(h)**2
        B+=abs(r/k)**2
        change+=abs(z*z-h*h)/k
        real+=sqrt(3)/pi*chi[k%6]*(z*z-h*h).real/k
        full+=sqrt(3)/pi*chi[k%6]*(h*h).real/k
    bound=2*sqrt(A*B)+K*B
    assert change<=bound+1e-6
    assert B<=4*pi*pi*sum(t*t*(y-x) for t,x,y in zip(L,phases,phases[1:]))+1e-6
    assert abs(real)<=sqrt(3)/pi*change+1e-6
    print(n,K,len(pairs),max(map(abs,L),default=0),W,G,
          *(format(v,'.7f') for v in (A/n**2,B,change,bound,full,real)),sep=',')

print('n,K,pairs,peak_prefix,W_f,W_g,A_over_n2,B,absolute_change,cs_bound,low_full,low_g_minus_f')
for n in (251,900,2045,4096,10000):audit(n)
