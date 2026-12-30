"""Run python trans_check.py > trans.csv. All sums use integer endpoints."""
from bisect import bisect_right
from math import isqrt
from itertools import accumulate

def sieve(H):
    mu=[1]*(H+1)
    prime=bytearray([1])*(H+1)
    for p in range(2,H+1):
        if prime[p]:
            for i in range(p,H+1,p):
                prime[i]=0
                mu[i]*=-1
            for i in range(p*p,H+1,p*p):
                mu[i]=0
    for i in range(0,H+1,2): mu[i]=0
    for i in range(0,H+1,3): mu[i]=0


    return mu

import csv
from pathlib import Path

def check(row):
    n,H,D,Q,L=[int(row[key]) for key in ['n','H','D','Qstar','L']]
    mu=sieve(H)
    V=[a for a in range(n+1,H+1) if mu[a]]
    assert len(V)==D
    edges={}
    for i in range(2,(2*H).bit_length()):
        p=1<<i
        r=3
        while p*r<=2*H: r*=3
        index={(a%p,a%r):a for a in V}
        assert len(index)==D
        used=set()
        for a in V:
            for key in [(a%p,-a%r),(-a%p,a%r)]:
                b=index.get(key)
                if b is None or b<=a or (a+b)%Q==0: continue
                assert a not in used and b not in used
                used.update((a,b))
                edges.setdefault((a,b),[]).append((p,r))
    def term(a,b):
        return 2*mu[a]*mu[b]*(1+(3*n*n<2*a*b<=4*n*n))
    if n==900:
        assert (16,243) in edges[919,1511] and (128,27) in edges[919,1513]
        assert (term(919,1511),term(919,1513))==(4,-4)
        assert (16,243) in edges[941,1427] and (512,9) in edges[941,1453]
        assert (term(941,1427),term(941,1453))==(4,4)
    raw=outside=count=0
    for i,a in enumerate(V):
        for b in V[i+1:]:
            if (a+b)%Q==0: continue
            count+=1
            raw+=term(a,b)
            if (a,b) not in edges: outside+=term(a,b)
    assert raw==L and outside+sum(term(*e) for e in edges)==L
    used=set()
    T=0
    for a,b in sorted(edges):
        if a not in used and b not in used:
            used.update((a,b))
            T+=term(a,b)
    assert abs(T)<=2*D
    return n,D,count,len(edges),outside,len(used)//2,T,L-T,L

if __name__=='__main__':
    f=Path(__file__).resolve().with_name('fold.csv')
    if not f.exists(): f=f.parent.parent/'ConductorFold'/f.name
    print('n,D,early_edges,reachable_edges,outside_signed,greedy_edges,T,U,L')
    for row in csv.DictReader(f.read_text().splitlines()):
        print(*check(row),sep=',')
