"""Independent check of whole-band signed masses via Mertens recursion."""
from functools import cache
import numpy as np
from math import isqrt
N=2000000
z=np.ones(N+1,dtype=np.int32)
z[0]=0
pr=np.ones(N+1,dtype=bool)
for p in range(2,N+1):
    if pr[p]:
        pr[p*p::p]=False
        z[p::p]*=-1
        z[p*p::p*p]=0
F=z.cumsum()
@cache
def M(n):
    if n<=N:return int(F[n])
    i=2
    ret=1
    while i<=n:
        v=n//i
        j=n//v
        ret-=(j-i+1)*M(v)
        i=j+1
    return ret
def restricted(n):
    r=0
    while n:
        k=n
        while k:
            r+=M(k)
            k//=3
        n//=2
    return r
for n,want in [(2263139,-23),(1130000000,8240),(3390000000,-5939)]:
    mass=restricted(isqrt(3*n*n))-restricted(n)
    assert mass==want
    print(n,mass,flush=True)
