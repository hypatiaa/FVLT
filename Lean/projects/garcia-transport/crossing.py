from collections import Counter
from math import gcd
n=35**3
m=[1]*(n+1)
for p in range(2,n+1):
    if all(p%i for i in range(2,int(p**.5)+1)):
        for i in range(p,n+1,p):m[i]*=-1
        for i in range(p*p,n+1,p*p):m[i]=0
A=[x for x in range(n//2+1,n+1) if m[x] and gcd(x,6)==1]
support=set(A)
mate={}
for a in A:
    if a in mate:continue
    b=min((b for b in A if b not in mate and m[b]==-m[a]),key=lambda b:(abs(a-b),b),default=None)
    if b:mate[a]=b;mate[b]=a
assert mate[21451]==21491 and mate[39515]==39755
c=Counter()
for b in range(2,36):
    for a in range(b//2+1,b):
        if gcd(a,b)!=1:continue
        for d in range(n//(2*a)+1,n//b+1):
            u,v=d*a,d*b
            if u not in support or v not in support:continue
            if mate.get(u)==v or (u not in mate and v not in mate):continue
            x,z=(u,v) if u in mate and (v not in mate or min(u,mate[u])<min(v,mate[v])) else (v,u)
            w=mate[x]
            if max(w,z)//gcd(w,z)<=35:continue
            sign=2*m[w]*m[z]
            assert sign==-2*m[u]*m[v] and (b==35 or sign==-2)
            if (u,v)==(21451,39515):
                assert w==21491 and sign==2
                print('witness',a,b,d,u,v,w,z,sign)
            c[sign]+=1
print('negative',c[-2],'positive',c[2],'net',2*(c[2]-c[-2]))
