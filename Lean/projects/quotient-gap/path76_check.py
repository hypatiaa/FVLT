"""One joint grid for all digits. Three offsets measured separately."""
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

scale=1<<96
def logbox(a,b):
    # 2 atanh((a-b)/(a+b)). 60 terms, remainder < one grid unit.
    x,y=a-b,a+b
    assert abs(2*x)<=y
    z=sum((2*scale*x**k)//(k*y**k) for k in range(1,120,2))
    return z-1,z+61

def site(a,n):
    lo,hi=logbox(a**4,3*n**4)
    u,v=logbox(16,9)
    return min(lo*scale//u,lo*scale//v),max(hi*scale//u,hi*scale//v)+1

def audit(n,mode):
    mu=sieve(isqrt(3*n*n))
    A=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in A]
    g=refresh(n,A,f)

    V=[(a,t,site(a,n)) for a,t in zip(A,f if mode=='full' else g) if t]
    D=len(V)
    M=sum(t for _,t,_ in V)**2
    K=(max(256,n)-1).bit_length()
    Q=1<<K
    def average(r,j):
        # Endpoints in units of 1/(3Q), interval length 3*2^j.
        length=3<<j
        x=(r<<j)%(3*Q)
        return F(sum(max(0,min(x+length,b)-max(x,a)) for a,b in [(Q,2*Q),(4*Q,5*Q)]),length)
    for offset in (0,Q%3,(2*Q)%3):
        graph={}
        bins=[0]*Q
        W=0
        for i,(a,s,(l,h)) in enumerate(V):
            for b,t,(v,w) in V[:i+1]:
                def idx(z):return ((Q*(z+3*scale)-offset*2*scale)//(6*scale))%Q
                k=idx(l+v)
                assert k==idx(h+w)
                wt=s*t*(1+(a!=b))
                bins[k]+=wt
                W+=wt*(1+(3*n*n<2*a*b<=4*n*n))
                r=3*k+offset
                for u in (Q,2*Q):
                    if r<u<r+3:
                        for c,d in {(a,b),(b,a)}:
                            assert u not in graph.setdefault(c,{})
                            graph[c][u]=d

        seen=set()
        biggest=E=0
        for a in graph:
            if a in seen:continue
            todo=[a]; S=set()
            while todo:
                p=todo.pop()
                if p in S:continue
                S.add(p)
                todo.extend(graph[p].values())
            assert seen.isdisjoint(S)
            seen.update(S)
            count=sum(len(graph[p]) for p in S)
            assert len(S)<=4 and 2*count<=3*len(S)
            if offset:assert count==len(S)
            biggest=max(biggest,len(S))
            E+=count
        assert sum(bins)==M
        P=[sum(w*average(3*k+offset,j) for k,w in enumerate(bins) if w) for j in range(K+1)]
        assert P[-1]==F(M,3)
        C=[F(-1,2)**j*(P[j]-F(M,3)) for j in range(K+1)]
        digits=[u-v for u,v in zip(C,C[1:])]
        R=W-M-P[0]
        assert F(4*M,3)+sum(digits)+R==W and abs(R)<=F(2*E,3)<=D
        print(n,mode,D,Q,offset,E,len(seen),biggest,W,F(4*M,3),sum(digits),R,' '.join(map(str,digits)),sep=',')

print('n,mode,D,Q,offset,ordered_boundary,vertices,max_component,W,constant,digit_sum,residual,digits')
for n in (400,900,2000,5000):
    for mode in ('full','refresh'):audit(n,mode)
