from math import gcd
from collections import Counter
n=35**3
m=[1]*(n+1)
for p in range(2,n+1):
    if all(p%i for i in range(2,int(p**.5)+1)):
        for i in range(p,n+1,p):m[i]*=-1
        for i in range(p*p,n+1,p*p):m[i]=0
A=[x for x in range(n//2+1,n+1) if m[x] and gcd(x,6)==1]
for u,v in [(21451,21491),(21731,21491)]:
    assert m[u]==-m[v]
    c=Counter()
    for z in A:
        if z in (u,v):continue
        for a,b in [(u,v),(v,u)]:
            if max(a,z)<=35*gcd(a,z) and max(b,z)>35*gcd(b,z):
                c[2*m[b]*m[z]]+=1
    print(u,v,c,2*(c[2]-c[-2]))
from density import rows
deg=Counter()
for a,b,s,_ in rows(35):
    for d in range(n//(2*a)+1,n//b+1):
        if gcd(d,6)==1 and m[a*d] and m[b*d]:
            deg[a*d]+=s
            deg[b*d]+=s
print(min(deg.values()),[(u,m[u]) for u in A if deg[u]<0][:6])

