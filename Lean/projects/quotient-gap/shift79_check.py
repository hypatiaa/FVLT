"""Mixed term, oriented separately at each pair, integer sliding means."""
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
    def K(i,j):return int(3*n*n<2*V[i]*V[j]<=4*n*n)
    def form(a,b):
        pref=list(accumulate(b,initial=0))
        return sum(a)*sum(b)+sum(x*(pref[bisect_right(V,2*n*n//v)]-
            pref[bisect_right(V,3*n*n//(2*v))]) for v,x in zip(V,a))
    W,G,X,R=form(f,f),form(g,g),form(p,g),form(p,p)
    assert W==G+2*X+R

    M=isqrt(3*n*n)
    F0=sieve(M+isqrt(n)+2)
    P=list(accumulate(F0,initial=0))
    def shifts(a,H):
        lo=max(n+1,3*n*n//(2*a)+1)
        hi=min(M,2*n*n//a)
        return lo,hi,P[hi+1]-P[lo] if lo<=hi else 0
    T=cost=0
    for h in sorted(set(h for _,_,h in pairs)):
        H=isqrt(h)
        diff=[0]*(M+2)
        value=raw=count=0
        for i,j,k in pairs:
            if k!=h:continue
            count+=1
            a,b,x=shifts(V[i],H)
            c,d,y=shifts(V[j],H)
            sign=1 if x>=y else -1
            raw+=f[i]*(x-y)
            value+=abs(x-y)
            for lo,hi,w in ((a,b,sign),(c,d,-sign)):
                if lo<=hi:
                    diff[lo]+=w;diff[hi+1]-=w
        C=list(accumulate(diff))
        assert max(map(abs,C))<=8
        assert sum(C[i]*F0[i] for i in range(n+1,M+1))==value
        smooth=mass=0
        for i in range(n+1,M+1):
            t=P[i+H]-P[i]
            mass+=abs(t)
            smooth+=C[i]*t
        assert abs(smooth)<=8*mass
        err=abs(H*value-smooth)
        assert err<=2*count*H*(H-1)
        T+=raw;cost+=value
        print(n,h,count,H,raw,value,max(map(abs,C)),F(smooth,H),F(err,H),2*count*(H-1),F(mass,H),W,G,R,sep=',')
    assert T==X+R and G-W==R-2*T and abs(T)<=cost
    print(n,'all',len(pairs),'',T,cost,'','','','','',W,G,R,sep=',')

print('n,h,pairs,H,mixed,absolute_pair_sum,overlap,smoothed,error,error_cap,moving_l1,full,survivor,removed')
for n in (251,900,2045,4096,10000,50000,200000):audit(n)
