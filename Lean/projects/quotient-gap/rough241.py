from math import gcd,isqrt,prod
from collections import Counter
print('X,h,Y,marks,actualHits,controlHits,coprime,rough,inverseFailures,coveredFailures')
for h in (16,32,64,128):
 X=h**3; B=isqrt(3*X*X)
 mu=[1]*(B+1);seen=bytearray(B+1);pr=[]
 for p in range(2,B+1):
  if seen[p]:continue
  pr.append(p);seen[p::p]=bytes([1])*(B//p)
  for j in range(p,B+1,p):mu[j]*=-1
  for j in range(p*p,B+1,p*p):mu[j]=0
 def hits(g):
  a=r=0
  for n in range(X+1,B+1):
   if gcd(n,6)==1:a+=g[n]
   if abs(a)==h:r+=1;a=0
  return r
 actual=hits(mu)
 for Y in (11,31,97):
  R=prod(p for p in pr if 5<=p<=Y)
  marks={};cnt=Counter();g=[0]*(B+1);g[1]=1
  for n in range(X+1,B-11,24):
   a=n+((1-n)%12)
   if mu[a] and gcd(a,R)==1:marks[a]=(-1)**(len(marks)//(3*h))
  for n in range(2,B+1):
   if not mu[n] or gcd(n,6)>1:continue
   d=gcd(n,R)
   if d>1:g[n]=mu[d]*g[n//d]
   elif n in marks:g[n]=marks[n]
   else:g[n]=(-1)**cnt[n%12];cnt[n%12]+=1
   assert abs(g[n])==1
  E=[0]*(B+1)
  for n in range(1,B+1):
   if g[n]:
    for j in range(((X//n)+1)*n,B+1,n):E[j]+=g[n]
  c=u=f=b=0
  for n in range(X+1,B+1):
   if gcd(n,6)>1:continue
   c+=1;u+=gcd(n,R)==1
   if E[n]:f+=1;b+=gcd(n,R)>1
  assert b==0
  print(X,h,Y,len(marks),actual,hits(g),c,u,f,b,sep=',',flush=True)
