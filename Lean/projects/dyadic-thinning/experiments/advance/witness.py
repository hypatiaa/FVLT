from math import gcd,isqrt
h,x,d=9952,33017419,8357
assert isqrt(3*x)==h
def mob(n):
 if gcd(n,6)>1:return 0
 v=1
 for p in range(5,isqrt(n)+1):
  if n%p==0:
   n//=p;v=-v
   if n%p==0:return 0
 return -v if n>1 else v
mu=[mob(i) for i in range(h+1)]
A=B=0
for i in range(5,d+1,6):
 if mu[i]:
  t={}
  for e in range(max(i,h//i)+1,h+1):
   if mu[e]:
    n=6*x//(i*e)
    if n<e:t[n]=t.get(n,0)+mu[e]
  a=sum(16<abs(z)<=32 for z in t.values())
  b=sum(32<abs(z)<=64 for z in t.values())
  A+=a*a;B+=4*b*b
 if i in [4175,4205,4211,5573,d]:print(i,A,B)
 if i==4175:assert A<864
 if i==4205:assert A==863
 if i==4211:assert A>=864
assert B==864
