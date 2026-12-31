from math import gcd,isqrt
from fractions import Fraction as F
def run(n):
 H=isqrt(3*n*n); U=1
 while (U+1)**3<=n:U+=1
 mu=[1]*(H+1); prime=[True]*(H+1)
 for p in range(2,H+1):
  if prime[p]:
   for i in range(p,H+1,p):prime[i]=False; mu[i]*=-1
   for i in range(p*p,H+1,p*p):mu[i]=0
 f=[mu[i] if gcd(i,6)==1 else 0 for i in range(H+1)]
 c=sum(F(f[i],i) for i in range(1,U+1))**2/3
 b=[0]*(H+1);b[1]=1
 for i in range(1,U+1):
  for j in range(1,H//i+1):
   if gcd(j,6)==1:b[i*j]-=f[i]
 assert not any(b[:U+1])
 a=[0]*(H+1)
 for i in range(U+1,H//(U+1)+1):
  for j in range(U+1,H//i+1):a[i*j]+=f[i]*b[j]
 r=[0]*(H+1)
 for i in range(1,U+1):
  for j in range(1,U+1):
   for k in range(1,H//(i*j)+1):
    if gcd(k,6)==1:r[i*j*k]+=f[i]*f[j]
 V=range(n+1,H+1)
 assert all(f[x]==a[x]-r[x] for x in V)
 square={x for t in range(U+1,isqrt(H)+1) for x in range(t*t,H+1,t*t)}
 W=AA=AB=BB=drop=0
 p,q=c.numerator,c.denominator
 for x in V:
  for y in V:
   K=1+int(3*n*n<2*x*y<=4*n*n)
   W+=K*f[x]*f[y]
   AA+=K*a[x]*a[y]
   AB+=K*(a[x]+a[y])
   BB+=K
   if gcd(x,y)>U or x in square or y in square:drop+=K*(q*a[x]-p)*(q*a[y]-p)
 raw=AA-c*AB+c*c*BB
 removed=F(drop,q*q)
 return n,U,W,AA,float(-c*AB),float(c*c*BB),float(raw-W),float(removed),float(raw-removed)
for n in [40,900,2000,5000]: print(*run(n))
