"""Small exact check of the signed kernel and full phase average. Python 3."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, isqrt, prod
from itertools import accumulate
import json

def factors(n):
    d=2
    while d*d<=n:
        while n%d==0:
            yield d
            n//=d
        d+=1
    if n>1: yield n

def mu(n):
    f=list(factors(n))
    return 0 if len(set(f))<len(f) else (-1)**len(f)

m=[0]+[mu(i) for i in range(1,30028)]
a=[v if gcd(i,6)==1 else 0 for i,v in enumerate(m)]
M=list(accumulate(m))
P=list(accumulate(a))
def V(x):return P[x]-P[x//2]
def D(n):
    return sum(gcd(j,6)==1 for j in range(n//2+1,n+1))
def kernels(i):
    return D(i//3)-2*D(i//6),D(i//2)-3*D(i//6)

table=[kernels(i) for i in range(72)]
assert all(u*v>=0 and abs(u+v)<=5 for u,v in table)
assert Counter(u*v for u,v in table)=={0:22,1:10,2:12,4:16,6:12}
def joint(x):
    h=isqrt(3*x)
    vals=[0,0]
    leaf=rows=0
    for d in range(1,h+1):
        g=0
        for e in range(1,h+1):
            u,v=table[(6*x//(d*e))%72]
            w=a[d]*a[e]
            vals[0]+=w*u
            vals[1]+=w*v
            if e>d and d*e>h:
                g+=w*(u+v)
                leaf+=(w*(u+v))**2
        rows+=g*g
    assert vals==[k*V(x)-V(k*x) for k in [2,3]]
    return [V(x),*vals,sum(vals),rows-leaf]

def energy(x):
    def conv(n,f):
        return sum(Q(f(n//k),k) for k in range(1,n+1) if gcd(k,6)==1)
    def U(n):return conv(n,V)
    total=Q(0)
    for r in range(1,x+1):
        if gcd(r,6)!=1:continue
        n=x//r
        s=conv(n,lambda j:M[j])
        assert s==U(n)-U(n//3)
        total+=s*s*prod(1-Q(1,p*p) for p in set(factors(r)))
    return total

for n in range(1,len(M)):assert M[n]==V(n)-V(n//3)
for x in range(12,2001):joint(x)
assert joint(1418)==[0,30,17,47,1112]
assert joint(10009)[-1]==-4098
assert energy(35)==Q(11406730956,756261275)
assert round(float(energy(1418)),9)==832.651955174
print(json.dumps({'checked_junctions':[12,2000],'Mertens_checked_through':len(M)-1,'columns':['V','A2','A3','J','B0'],'examples':{x:joint(x) for x in [16,35,1418,10009]},'E6':{x:float(energy(x)) for x in [35,1418]}},indent=2))
