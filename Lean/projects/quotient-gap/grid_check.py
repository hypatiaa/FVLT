"""Run python grid_check.py > grid.csv. All sums use integer endpoints."""
from pathlib import Path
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

from functools import cache
from collections import Counter

def shell(p,t,i):
    return (p**i if i<=t else 0)-(p**(i-1) if 0<i<=t+1 else 0)

@cache
def grid(N,t,s):
    # Exact shell products and a separate telescoping along the triadic coordinate.
    k=sum(shell(2,t,i)*shell(3,s,j) for i in range(t+2) for j in range(s+2)
          if 12*2**i*3**j<=N)
    alt=0
    for i in range(t+2):
        d=12*2**i
        if d>N: break
        r=1
        while d*r*3<=N: r*=3
        if r<=3**s: alt+=shell(2,t,i)*r
    assert k==alt
    if 72*2**t*3**s<=N: assert k==0
    # An exponent-zero character has conductor one on that axis.
    exact=sum(shell(2,t,i)*shell(3,s,j) for i in range(t+2) for j in range(s+2)
              if (4*2**i if i else 1)*(3*3**j if j else 1)<=N)
    if 72*2**t*3**s<=N: assert exact==0
    return k,exact

def check(row):
    n,H,D,Q,L=[int(row[key]) for key in ['n','H','D','Qstar','L']]
    mu=sieve(H)
    V=[a for a in range(n+1,H+1) if mu[a]]
    assert len(V)==D
    prefix=list(accumulate([0]*(n+1)+mu[n+1:]))
    fast=prefix[H]**2
    for a in V:
        fast+=mu[a]*(prefix[min(H,2*n*n//a)]-prefix[min(H,3*n*n//(2*a))])
        fast-=1+(3*n*n<2*a*a<=4*n*n)
        b=(a+n)//Q*Q+Q-a
        if b<=H and b!=a:
            fast-=mu[a]*mu[b]*(1+(3*n*n<2*a*b<=4*n*n))
    assert fast==L
    count=Counter()
    signed=Counter()
    absolute=Counter()
    v3=[0]*(2*H+1)
    for z in range(3,2*H+1,3): v3[z]=1+v3[z//3]
    for i,a in enumerate(V):
        for b in V[i+1:]:
            d,u=b-a,b+a
            if u%Q==0: continue
            x=max(d&-d,u&-u)
            y=max(v3[d],v3[u])
            key=x.bit_length()-3,y-1
            g=2*mu[a]*mu[b]*(1+(3*n*n<2*a*b<=4*n*n))
            count[key]+=1
            signed[key]+=g
            absolute[key]+=abs(g)
    assert sum(signed.values())==L
    interior=blind=bulk=S=C=mass=exactS=exactC=exactZero=0
    for (t,s),size in count.items():
        k,e=grid(2*H,t,s)
        exactS+=signed[t,s]*e
        exactC+=signed[t,s]*(e-1)
        if e==0: exactZero+=size
        if 72*2**t*3**s<=2*H:
            interior+=size
            bulk+=signed[t,s]
        if k==0: blind+=size
        S+=signed[t,s]*k
        C+=signed[t,s]*(k-1)
        mass+=absolute[t,s]*abs(k-1)
    assert S-C==L and mass>=2*blind>=2*interior
    assert exactS-exactC==L and exactZero>=interior
    return n,D,sum(count.values()),interior,blind,bulk,S,C,L,mass,exactZero,exactS,exactC

if __name__=='__main__':
    f=Path(__file__).resolve().with_name('fold.csv')
    if not f.exists(): f=f.parent.parent/'ConductorFold'/f.name
    print('n,D,early_pairs,interior_pairs,zero_grid_pairs,interior_signed,S,C,L,complement_absolute,exact_zero,exact_S,exact_C')
    for row in csv.DictReader(f.read_text().splitlines()):
        print(*check(row),sep=',')
