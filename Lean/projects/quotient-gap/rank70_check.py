"""Whole population and first large-prime test. Widths in cofactor units."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,gcd
from bisect import bisect_left,bisect_right
from itertools import accumulate
import sys
from collections import Counter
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


def run(n,p,A,w,policy):
    n2=n*n
    def lo(a): return 3*n2//(2*p*p*a)
    def hi(a): return 2*n2//(p*p*a)
    def form(B,v):
        pref=list(accumulate(v,initial=0))
        return pref[-1]**2+sum(s*(pref[bisect_right(B,hi(t))]-
            pref[bisect_right(B,lo(t))]) for t,s in zip(B,v))
    W=form(A,w)
    left=[a for a in A if 20*p*a<21*n]
    right=[a for a in reversed(A) if 60*n<42*p*a and 2*p*a<3*n]
    X,Y=[],[]
    i=0
    for y in right:
        if X and X[-1]>lo(y): continue
        while i<len(left) and left[i]<=lo(y): i+=1
        if i==len(left): break
        X.append(left[i])
        Y.append(y)
        i+=1
    assert all(2*p*p*a*y!=3*n2 for a,y in zip(X,Y))
    assert len(set(X+Y))==2*len(X)
    # Four separate groups in reciprocal order per packet.
    m=min(4,max(1,len(X)//4))
    k=len(X)//(4*m)
    if k:
        for sign in (-1,1):
            v={}
            co=[1,-2,3,-4][:m]
            for j,c in enumerate(co):
                t=4*j*k
                for B,offset,z in [(Y,0,sign*c),(X,1,c),(Y,2,-sign*c),(X,3,-c)]:
                    for a in B[t+offset*k:t+(offset+1)*k]:
                        assert a not in v
                        v[a]=z
            P=sorted(v)
            z=[v[a] for a in P]
            assert not sum(z) and 2*form(P,z)==sign*k*sum(t*t for t in z)
    for b in (6,30,210):
        start=n//p+1
        B=[start+(t-start)//b*b for t in A]
        m0=Counter()
        for t,s in zip(B,w): m0[t]+=s
        C=sorted(m0)
        coarse=form(C,[m0[t] for t in C])
        assert coarse==form(B,w)
        diffs=[bisect_right(B,lo(t))-bisect_right(A,lo(a))+
               bisect_right(B,hi(t))-bisect_right(A,hi(a)) for a,t in zip(A,B)]
        assert max(diffs,default=0)<=6*b and abs(W-coarse)<=sum(diffs)
        print(n,policy,p,len(A),len(X),m if k else 0,k,b,len(C),max(diffs,default=0),W,coarse,W-coarse,sep=',')

print('n,mode,p,active,interlaced,packets,k,width,rows,max_boundary_changes,W,coarse,error')
for n in (900,10000,200000,1000000):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in V]
    p=isqrt(2*n)+1
    while any(p%j==0 for j in range(2,isqrt(p)+1)): p+=1
    for mode,u in [('full',f),('refresh',refresh(n,V,f))]:
        for r in (1,p):
            pairs=[(a//r,w) for a,w in zip(V,u) if w and a%r==0]
            run(n,r,[a for a,w in pairs],[w for a,w in pairs],mode)
