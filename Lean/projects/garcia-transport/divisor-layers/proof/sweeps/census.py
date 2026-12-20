from math import isqrt
import json
N=2**22
f=[0]*(N+1)
for p in range(2,N+1):
 if not f[p]:
    for k in range(p,N+1,p):f[k]=p
for row in json.load(open("results.json")):
 X=row['X'];counts=[0]*2;blocked=[0]*2
 for n in range(X//2+1,X+1):
    m=n;i=0
    while m>1 and f[m]>19:
        p=f[m];m//=p
        if m%p==0:break
        i+=1
    if m!=1:continue
    counts[i%2]+=1
    if f[n]**2<=n:blocked[i%2]+=1
 a,b=[x-y for x,y in zip(counts,blocked)]
 print(X,counts,blocked,sum(blocked)+abs(a-b),sum(row['unmatched'].values()))
