from math import gcd,isqrt
from fractions import Fraction as F
def run(n):
 H=isqrt(3*n*n); U=1
 while (U+1)**4<=n:U+=1
 mu=[1]*(H+1); prime=[True]*(H+1)
 for p in range(2,H+1):
  if prime[p]:
   for i in range(p,H+1,p):prime[i]=False; mu[i]*=-1
   for i in range(p*p,H+1,p*p):mu[i]=0
 f=[mu[i] if gcd(i,6)==1 else 0 for i in range(H+1)]
 M=isqrt(4*n-1)+1
 r=sum(F(f[i],i) for i in range(1,M+1))
 b=[0]*(H+1);b[1]=1
 for i in range(1,U+1):
  for j in range(1,H//i+1):
   if gcd(j,6)==1:b[i*j]-=f[i]
 assert not any(b[:U+1])
 v=[0]*(H+1)
 T=[0]*(H+1)
 for i in range(M+1,H//(U+1)+1):
  for j in range(U+1,H//i+1):
   assert j*j<n
   v[i*j]+=f[i]*b[j]
   if i<=2*M:T[i*j]+=i*b[j]
 C=[0]*(H+1)
 for i in range(1,M+1):
  for j in range(1,U+1):
   for k in range(1,H//(i*j)+1):
    if gcd(k,6)==1:C[i*j*k]+=f[i]*f[j]
 V=range(n+1,H+1)
 assert all(f[x]==v[x]-C[x] for x in V)
 assert sum((F(f[i],i)+r/M for i in range(M+1,2*M+1)),F(0))==sum(F(f[i],i) for i in range(1,2*M+1))
 p,q=(r/M).as_integer_ratio()
 g=[q*v[i]+p*T[i] for i in range(H+1)]
 W=raw=drop=0
 for x in V:
  for y in V:
   K=1+int(3*n*n<2*x*y<=4*n*n)
   W+=K*f[x]*f[y]
   val=K*g[x]*g[y]
   raw+=val
   if gcd(x,y)>U:drop+=val
 P=list(accumulate((g[x]-q*f[x] for x in V),initial=0))
 return n,U,M,W,float(F(raw,q*q)),float(F(raw-drop,q*q)),float(F(max(P)-min(P),q))
from itertools import accumulate
for n in [40,900,2000,5000]:print(*run(n))
