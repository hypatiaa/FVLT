"""Exact three-cell collars on the physical log grid. Site intervals as in BoundaryPath."""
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

    adj=[{},{}]
    E=R=inside=rest=0
    bnds=(Q//3,2*Q//3)
    for i,(a,s,(l,h)) in enumerate(V):
        for b,t,(v,w) in V[:i+1]:
            def cell(z):return ((z+3*scale)*Q//(6*scale))%Q
            k=cell(l+v)
            assert k==cell(h+w)
            mult=1+(a!=b)
            val=int(3*n*n<2*a*b<=4*n*n)
            wt=mult*s*t
            inside+=wt*val
            if min(abs(k-c) for c in bnds)>1:
                rest+=wt*val
                continue
            c=int(abs(k-bnds[1])<=1)
            E+=mult
            R+=wt*val
            for u,p in {(a,b),(b,a)}:
                adj[c].setdefault(u,[]).append(p)
    assert R+rest==inside
    S={a:s for a,s,_ in V}
    double=[]; anti=[]; pairs=set()
    for c in (0,1):
        for a,VV in adj[c].items():
            assert len(VV)<=2
            if len(VV)==2:
                b,d=sorted(VV)
                double.append((c,a,b,d))
                assert d-b in (2,4)
                if c==0:assert d-b==2
                if S[b]!=S[d]:
                    anti.append((c,a,b,d))
                    if mode=='refresh':
                        assert d-b==4 and S.get(b-2)==S[b] and S.get(d+2)==S[d]
            for b in VV:
                u=(a,sorted(VV).index(b)); v=(b,sorted(adj[c][b]).index(a))
                pairs.add((c,min(u,v),max(u,v)))
    G={}
    for c,a,b in pairs:
        for i,j in {(a,b),(b,a)}:
            assert c not in G.setdefault(i,{})
            G[i][c]=j
    seen=set()
    for start in G:
        if start in seen:continue
        todo=[start]; group=set()
        while todo:
            p=todo.pop()
            if p not in group:
                group.add(p)
                todo.extend(G[p].values())
        assert seen.isdisjoint(group)
        seen.update(group)
        assert len(group)<=4 and 2*sum(len(G[p]) for p in group)<=3*len(group)
    assert abs(R)<=E==sum(map(len,G.values()))<=3*D
    if n==251 and mode=='full':assert (0,281,335,337) in double
    if n==2045 and mode=='refresh':assert (1,2377,3517,3521) in anti
    example='-'.join(map(str,min(double))) if double else ''
    print(n,mode,D,Q,E,len(double),len(anti),example,M,rest,R,M+inside,sep=',')

print('n,mode,D,Q,ordered_collar,double_rows,opposed,first_color_site_partners,total_square,interior,collar,W')
for n in (251,400,500,900,1024,2000,2045,4096,5000):
    for mode in ('full','refresh'):audit(n,mode)
