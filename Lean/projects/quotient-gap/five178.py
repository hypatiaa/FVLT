from math import isqrt,gcd
from fractions import Fraction as F
from itertools import accumulate
from bisect import bisect_right
def sample(n,k):
 h=isqrt(3*n*n)
 mu=[1]*(h+1)
 prime=[True]*(h+1)
 for p in range(2,h+1):
  if prime[p]:
   for i in range(p,h+1,p):
    prime[i]=False
    mu[i]*=-1
   for i in range(p*p,h+1,p*p):mu[i]=0
 xs=[i for i in range(n+1,h+1) if gcd(i,6)==1 and mu[i]]
 pref=list(accumulate((mu[x] for x in xs),initial=0))
 w=pref[-1]**2+sum(mu[x]*(pref[bisect_right(xs,2*n*n//x)]-pref[bisect_right(xs,3*n*n//(2*x))]) for x in xs)
 r=F(4,3)
 ticks=[]
 for x in xs:
  v=F(2*x*x,3*n*n)
  j=next(i for i in range(-2,3) if 1<v/r**i<r)
  q=v/r**j
  ticks.append((r/q if j%2 else q, [mu[x] if i==j else 0 for i in [-2,0,2,-1,1]]))
 ticks.sort()
 assert len(set(t for t,_ in ticks))==len(xs)
 def calc(width):
  a=b=c=d=e=area=cap=0
  for i in range(0,len(ticks),width):
   blk=ticks[i:i+width]
   A,B,C,D,E=map(sum,zip(*(t for _,t in blk)))
   area+=e*(A-B)+d*(B-C)-E*(a-b)-D*(b-c)
   a+=A;b+=B;c+=C;d+=D;e+=E
   cap+=len(blk)**2//4
  Q=(a+b+c+d+e)**2+b*b+2*a*c+2*d*e+b*e+c*d+a*e+b*d
  return Q,area,cap
 q,t,_=calc(1)
 assert w==q+t
 _,u,cap=calc(k)
 assert abs(t-u)<=cap
 return n,len(xs),k,w,q,t,u,t-u,cap
if __name__=='__main__':
 for n in range(1,301):sample(n,1+n%17)
 print('n,sites,width,W,Q,area,coarse,omitted,cap')
 for n in [40,900,2000,5000,20000,100000,500000]:
  print(*sample(n,isqrt(n)),sep=',')
