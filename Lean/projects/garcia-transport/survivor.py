"""Reproduce the original greedy transport with signed survivor accounting."""
from pathlib import Path
import csv
from math import gcd
from itertools import combinations
from collections import Counter
root=Path(__file__).resolve().parent
print('N,cap,free_PP,free_PC,free_CC,internal,leak,H')
for row in csv.DictReader((root/'results.csv').open()):
    N,Y,B=map(int,(row['N'],row['Y'],row['cap']))
    mu=[1]*(N+1)
    prime=[True]*(N+1)
    for p in range(2,N+1):
        if prime[p]:
            for n in range(p,N+1,p):
                if n!=p:prime[n]=False
                mu[n]*=-1
            for n in range(p*p,N+1,p*p):mu[n]=0
    band=[n for n in range(N//2+1,N+1) if gcd(n,6)==1 and mu[n]]
    def height(x,y):return max(x,y)//gcd(x,y)
    mate={}
    for a in band:
        if a in mate:continue
        b=min((b for b in band if b not in mate and mu[b]==-mu[a] and height(a,b)<=B),
              key=lambda b:(abs(a-b),b),default=None)
        if b:mate[a]=b;mate[b]=a
    out=Counter()
    for a,b in combinations(band,2):
        if height(a,b)<=Y:continue
        if a not in mate and b not in mate:key=prime[a]+prime[b]
        elif mate.get(a)==b:key='internal'
        else:
            x,z=(a,b) if a in mate and (b not in mate or min(a,mate[a])<min(b,mate[b])) else (b,a)
            if height(mate[x],z)>Y:continue
            key='leak'
        out[key]+=2*mu[a]*mu[b]
    if B<N:
        P=sum(prime[q] for q in band)
        S=sum(mu[q] for q in band if not prime[q])
        assert out[2]==P*(P-1) and out[1]==-2*P*S
    assert sum(out.values())==int(row['H'])
    print(N,B,out[2],out[1],out[0],out['internal'],out['leak'],sum(out.values()),sep=',')
