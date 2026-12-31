"""Exact LL checks only. Python standard library."""
from math import gcd,isqrt
from bisect import bisect_right
from collections import defaultdict
for j in range(13):
    q=24<<j
    assert {i*i%q for i in range(q) if gcd(i,6)==1}==set(range(1,q,24))
def mu(a):
    s=1
    for p in range(2,isqrt(a)+1):
        if a%p==0:
            a//=p
            if a%p==0:return 0
            s=-s
    return -s if a>1 else s
n=3390000000
P=[p for p in range(n//1130+1,isqrt(3*n*n)//1957+1) if all(p%d for d in range(2,isqrt(p)+1))]
L=sorted((p*r,-mu(r)) for p in P for r in range(1130,1958) if gcd(r,6)==1 and mu(r))
print(len(P),len(L))
assert len(set(a for a,_ in L))==len(L)==5292
for q in (6,12,24,48,96,192):
    C={j:[] for j in range(q) if gcd(j,6)==1}
    F={j:[0] for j in C}
    for a,s in L:
        C[a%q].append(a)
        f=F[a%q]
        f.append(f[-1]+s)
    B=defaultdict(int)
    for a,s in L:
        for j,c in C.items():
            f=F[j]
            B[a%q,j]+=s*(f[-1]+f[bisect_right(c,2*n*n//a)]-f[bisect_right(c,3*n*n//(2*a))])
    assert all(B[i,j]==B[j,i] for i in C for j in C)
    v=list(B.values())
    print(q,len(v),min(v),max(v),sum(x<0 for x in v),sum(v))
    assert sum(v)==22198
