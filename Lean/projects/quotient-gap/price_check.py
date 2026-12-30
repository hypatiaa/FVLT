"""Run beside grid_check.py. Exact W in every world. Only the diversity column uses floats."""
from pathlib import Path
from bisect import bisect_right
from itertools import accumulate
from math import isqrt,gcd,hypot,sqrt
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'grid_check.py').exists() else here.parent/'SmallGrid'))
from grid_check import sieve

def test(n):
    N=n*n
    mu=sieve(isqrt(3*N))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in V]
    bounds=[(bisect_right(V,3*N//(2*a)),bisect_right(V,2*N//a)) for a in V]
    def form(g):
        p=list(accumulate(g,initial=0))
        assert p[-1]==sum(f)
        return p[-1]**2+sum(z*(p[j]-p[i]) for z,(i,j) in zip(g,bounds))
    W=form(f)
    if n==5000: assert W==-488
    slots=[0]*(1+len(V))
    for z,(i,j) in zip(f,bounds):
        slots[i]+=z
        slots[j]-=z
    M=sum(f)
    row=[(0,M)]
    for z,b in zip(f,slots): row.extend(((0,b),(z,0)))
    row.extend([(0,slots[-1]),(0,-M),(-M,0)])
    total=absolute=0
    budget=0.
    while len(row)>1:
        if len(row)%2: row.append((0,0))
        nxt=[]
        for i in range(0,len(row),2):
            x,y=row[i]
            u,v=row[i+1]
            d=y*u-x*v
            h=(hypot(x,y)+hypot(u,v)+hypot(x+u,y+v))/2
            assert 27*d*d<=4*h**4+1e-7
            total+=d
            absolute+=abs(d)
            budget+=2*h*h/(3*sqrt(3))
            nxt.append((x+u,y+v))
        row=nxt
    assert row==[(0,0)] and total==2*W
    candidates=[t for t in range((241*n+18999)//19000,121*n//9500+1)
                if mu[t] and gcd(t,5*17*19*79*101)==1]
    T=max(([t for t in candidates if mu[t]==s] for s in (1,-1)),key=len)
    k=len(T)//2
    T=T[:2*k]
    sites=[a*t for t in T for a in (79,85,95,101)]
    assert len(set(sites))==8*k and all(n<x<len(mu) and mu[x] for x in sites)
    vals=[]
    for A,B in ((0,0),(1,0),(0,1),(1,1)):
        used=set()
        for j,t in enumerate(T):
            a,b=(95*t,101*t) if (A if j<k else B) else (79*t,85*t)
            assert b-a==6*t and mu[a]==-mu[b]
            used.update((a,b))
        assert len(used)==4*k
        vals.append(form([0 if a in used else z for a,z in zip(V,f)]))
    w,x,y,z=vals
    assert w-x-y+z==-2*k*k
    print(n,M,W,absolute,round(budget,4),k,6*sum(T),*vals,w-x-y+z,sep=',')

print('n,M,W,absolute_determinants,diversity_budget,k,total_span,W00,W10,W01,W11,mixed')
for n in (900,5000,10000,100000,200000,500000,1000000,2000000):
    test(n)
