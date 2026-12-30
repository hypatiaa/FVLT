"""Exact root offset and inherited prime tree. Integer comparisons for rational scales."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,gcd
from bisect import bisect_left,bisect_right
from itertools import accumulate
import sys
from collections import defaultdict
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


def test(n,mode):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in V]
    g=f if mode=='full' else refresh(n,V,f)
    primes=bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if primes[p]:
            for b in range(p*p,n+1,p): primes[b]=0
    primes=[p for p in range(5,n+1) if primes[p]]
    def form(r,A,u):
        pref=list(accumulate(u,initial=0))
        return pref[-1]**2+sum(w*(pref[bisect_right(A,2*n*n//(r*r*a))]-
            pref[bisect_right(A,3*n*n//(2*r*r*a))]) for a,w in zip(A,u))
    levels=defaultdict(list)
    def visit(r,A,u,depth):
        W=form(r,A,u)
        indices={a:i for i,a in enumerate(A)}
        seen=set()
        child=baseline=delta=mass=0
        ps=primes[bisect_right(primes,isqrt(2*n//r)):bisect_right(primes,n//r)]
        # Exact upper certificate rounded up separately per prime.
        fee=sum((10**9+p-1)//p for p in ps)
        assert fee<=900000000
        for p in ps:
            t=r*p
            B=[b for b in range(n//t+1,isqrt(3*n*n)//t+1) if mu[b]]
            if not B: continue
            assert all(p*b in indices and mu[p*b]==-mu[b] for b in B)
            part=[p*b for b in B]
            assert seen.isdisjoint(part)
            seen.update(part)
            y=[-u[indices[a]] for a in part]
            z=[mu[b] for b in B]
            if mode=='refresh': z=refresh(F(n,t),B,z)
            assert all(v in (0,mu[b]) for b,v in zip(B,y))
            if mode=='full': assert y==z
            delta+=sum(v!=w for v,w in zip(y,z))
            baseline+=form(t,B,z)
            value=visit(t,B,y,depth+1)
            assert value==form(r,part,[-v for v in y])
            child+=value
            mass+=sum(y)**2
        levels[depth].append((r,W,child,baseline,delta,mass,fee,sum(u)**2,len(A)))
        return W
    root=visit(1,V,g,0)
    # Independently recover the low band from the exact table of the common clock.
    import csv
    with (here/'gainband.csv' if (here/'gainband.csv').exists() else here.parent/'GainBand'/'gainband.csv').open() as fh:
        row=max((v for v in csv.DictReader(fh) if int(v['n'])==n and v['policy']==mode),key=lambda v:int(v['H']))
    assert root==int(row['W'])
    low=F(row['signed_band'])
    if n==900 and mode=='refresh':
        # Active ticks of the H=16 GainBand assignment, in site order.
        J=[-2127,-2122,-2060,-2056,-2035,-1835,-1828,-1743,-1737,-1714,-1707,-1574,-1521,-1514,-1455,-1448,-1380,-1375,-798,-794,-466,-407,-404,-335,-332,-308,-301,-218,-211,144,151,331,403,406,415,468,476,523,595,599,796,1247,1287,1292,1387,1450,1459,1462,1522,1524,1573,1578,1635,1640,1706,1709,1832,1838,1903,1907,1965,1970,1976,2033,2047,2055,2128,2133,2191,2195,2346,2348,2385,2388,2458,2464,2517,2525,2569,2644,2708,2713,3425,3433,3438,3502,3506,3790,3793,3889,3944]
        A=[(a,w) for a,w in zip(V,g) if w]
        assert len(A)==len(J) and int(row['N'])==12288
        twice=0
        for i,(a,u) in zip(J,A):
            for j,(b,v) in zip(J,A):
                t=i+j
                assert (abs(t)<2048)==(3*n*n<2*a*b<=4*n*n)
                k=min(t%48,(-t)%48)
                twice+=u*v*(512*(abs(t)<2048)-172+2*(k<16)+(k==16))
        assert F(twice,512)==root-F(4*sum(g)**2,3)-low==F(23761,256)
    total=0
    for depth,records in sorted(levels.items()):
        r,W,child,baseline,delta,mass,fee,square,count=zip(*records)
        outside=sum(W)-sum(child)
        if depth: assert previous==sum(W)
        previous=sum(child)
        total+=outside
        main=F(4*sum(square),3)
        if not depth:
            high=root-main-low
            assert high+main+low==root
        print(n,mode,depth,len(records),sum(count),max(fee),sum(W),sum(child),outside,
              sum(child)-sum(baseline),sum(delta),sum(square)-sum(mass),
              main if not depth else '',low if not depth else '',high if not depth else '',sep=',')
    assert total==root and previous==0

print('n,mode,depth,nodes,sites,max_weight_upper_billionths,W,child,outside,refresh_defect,changed_sites,outside_constant_kernel,root_main,root_low,root_high')
for n in (40,900,5000,10000,50000,100000,200000):
    for mode in ('full','refresh'): test(n,mode)
