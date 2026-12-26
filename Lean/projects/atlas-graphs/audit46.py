from math import gcd,isqrt,floor,sqrt
from fractions import Fraction as Q
from functools import lru_cache
import csv
@lru_cache(None)
def wt(n):
 if gcd(n,30)!=1:return 0
 s=1 if n%5 in (1,4) else -1
 p=2
 while p*p<=n:
  if n%p==0:
   s=-s;n//=p
   if n%p==0:return 0
  p+=1 if p==2 else 2
 return -s if n>1 else s
xs=[floor(1e6*120**(k/59)) for k in range(60)]
rows=[]
with open('audit46.csv','w',newline='') as f:
 out=csv.writer(f);out.writerow(['X','low','high','missing','visible','count'])
 for k,x in enumerate(xs):
  assert x**59<=10**354*120**k<(x+1)**59
  l=h=v=M=0
  for r in range(x//266+1,x//143+1):
   if gcd(r,30*91*209)!=1 or not wt(r):continue
   sites=[m*r for m in [91,133,143,209]]
   inside=[n for n in sites if x//2<n<=x]
   if len(inside)!=3:continue
   z,=set(sites)-set(inside)
   if z<=x//2:l+=wt(z)
   else:h+=wt(z)
   v+=sum(wt(n) for n in inside);M+=1
  assert l+h+v==0
  row=[x,l,h,l+h,v,M];out.writerow(row);rows.append(row)
print('oppose,reinforce,exceed',sum(a*b<0 for x,a,b,t,v,m in rows),sum(a*b>0 for x,a,b,t,v,m in rows),sum(t*t>m for x,a,b,t,v,m in rows))
print('largest',max(rows,key=lambda r:Q(r[3]**2,r[-1])))
print('weighted ratio',float(sum(Q(t*t,x) for x,a,b,t,v,m in rows)/sum(Q(a*a+b*b,x) for x,a,b,t,v,m in rows)))
print('independent visible check passed')
