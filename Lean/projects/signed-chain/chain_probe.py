from math import isqrt
from fractions import Fraction as F
from json import dumps
N=1<<17
fac=list(range(N+1))
for p in range(2,isqrt(N)+1):
 if fac[p]==p:
  for j in range(p*p,N+1,p):fac[j]=min(fac[j],p)
a=[F(0),F(1)]
for n in range(2,N+1):
 p=fac[n]; m=n//p
 a.append(a[m]*F(1 if m%p==0 else 1-p,p))
def row(x,h):
 A=sum(a[x+1:x+h+1],F(0)); top=2*(x+h)
 l=F(0); b=F(0); k=0; o=F(0)
 for n in range(2*x+1,top+1,2):
  p=fac[n];o+=a[n]
  if p*p<=top:
   m=n//p
   l+=a[m]/p-(a[m] if m%p else 0)
  else:
   assert n==p
   k+=1;b+=1-F(1,p)
 assert l-b==o and abs(A*o-A*(l-k))<=abs(A)*k/(2*x+1)
 return A,l,F(k),o
from math import sqrt
def test(x,h,n):
 rows=[row(x<<t,h<<t) for t in range(n)]
 a,l,k,o=zip(*rows)
 dot=lambda u,v:sum((s*t for s,t in zip(u,v)),F(0))
 aa,kk,ll,lk,ak,al,ao=map(lambda pair:dot(*pair),[(a,a),(k,k),(l,l),(l,k),(a,k),(a,l),(a,o)])
 if not aa or not kk or not ll:return
 gram=aa*kk-ak*ak
 assert (kk*al-ak*lk)**2<=gram*(kk*ll-lk*lk)
 budget=aa/8
 diff=al-ak
 offset=ak*(lk-kk)
 safe=kk*budget>=offset and (kk*budget-offset)**2>=gram*(kk*ll-lk*lk)
 return dict(x=x,h=h,n=n,cos=float(lk)/sqrt(float(ll*kk)),projection_safe=safe,inside=diff<=budget,weighted_ok=ao<=aa/4,ratio=float(diff/aa),trueRatio=float(ao/aa),aa=float(aa),ak=float(ak),al=float(al),beta=float(lk/kk),drift=float(offset/(kk*aa)))
for n in (3,5,7,9):
 rows=[r for x in range(16,129,4) for h in (2,4,8,16) if (r:=test(x,h,n))]
 print(dumps(dict(n=n,total=len(rows),safe=sum(r['projection_safe'] for r in rows),inside=sum(r['inside'] for r in rows),weighted_ok=sum(r['weighted_ok'] for r in rows),example=max((r for r in rows if not r['weighted_ok'] and not r['inside']),key=lambda r:r['cos'],default=None))))
print(dumps(test(2,1,2)))
