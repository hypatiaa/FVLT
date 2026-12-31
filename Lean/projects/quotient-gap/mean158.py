"""Integer contact checks. Density and log averages are floating diagnostics."""
from math import gcd,isqrt,prod,sqrt
from collections import Counter
N=1000000
m=isqrt(3*N*N)
mu=[1]*(m+1)
seen=bytearray(m+1)
primes=[]
for p in range(2,m+1):
    if seen[p]:continue
    primes.append(p)
    for i in range(p,m+1,p):
        seen[i]=1
        mu[i]*=-1
    for i in range(p*p,m+1,p*p):mu[i]=0
C=11*(2*sqrt(3)-3)/108*prod(1-2/(p*p) for p in primes if p>=5)
print("truncated density",C)
def check(n,full=False):
    H=isqrt(3*n*n)
    rows={}
    for u,v in [(1,1),(5,7),(13,17),(17,23)]:
        for k in range((n-u)//18+1,(H-v)//24+1):
            a,b=18*k+u,24*k+v
            if not mu[a]*mu[b]:continue
            t,r=divmod(3*n*n,2*a)
            ok=r*b>=n*n if 4*a+1==3*b else r*b+n*n<2*a*b
            assert ok==(t==2*n*n//b)
            if ok:
                assert t not in rows
                rows[t]=(a,b)
    if full:
        V=[i for i in range(n+1,H+1) if mu[i] and gcd(i,6)==1]
        L={3*n*n//(2*a):a for a in V}
        U={2*n*n//b:b for b in V}
        assert rows=={t:(L[t],U[t]) for t in L.keys()&U.keys()}
    cnt=Counter((mu[a],mu[b]) for a,b in rows.values())
    if full:
        print(n,len(rows),[cnt[z] for z in [(1,1),(1,-1),(-1,1),(-1,-1)]])
        if n==N:
            print("residues mod 24", [sum(t%24==j for t in rows) for j in range(24)])
    return len(rows),sum(x*y*c for (x,y),c in cnt.items())
for n in (900,10000,100000,1000000):check(n,True)
weight=count=corr=0.
for n in range(10,5001):
    c,d=check(n)
    weight+=1/n
    count+=c/n**2
    corr+=d/n**2
print("10..5000",count/weight,corr/weight)
