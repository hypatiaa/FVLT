"""Python 3. All integer starts (exact geometry); logs and signed weights floating."""
from itertools import permutations
from bisect import bisect_right
from math import gcd,log,isqrt,sqrt
from random import Random
from functools import lru_cache
def fac(n):
 out=[]
 for p in range(2,isqrt(n)+1):
  if n%p==0:
   out.append(p)
   while n%p==0:n//=p
 if n>1:out.append(n)
 return out
def check(X,H):
 h=H//2
 assert H==2*h and H**3<=X**2 and H**10>X and H<5**10
 L=log(X)
 P={x:fac(x) for x in range(X+1,isqrt(3*X*X)+1) if gcd(6,x)==1}
 S=[x for x,qs in P.items() if all(x%(q*q) for q in qs)]
 signs=[(-1)**len(P[x]) for x in S]
 w={x:sum(log(p)/L for p in P[x] if p*p>L) for x in S}
 @lru_cache(None)
 def par(x,u):
  d=gcd(x,u)
  return d if x//d in P[x] and u//d in P[u] else 0
 for mode in ['actual','shuffle']:
  if mode=='shuffle':Random(X+H).shuffle(signs)
  f=dict(zip(S,signs))
  @lru_cache(None)
  def M(x,u):
   return f[x]*w[x]*f[u]*w[u] if gcd(x,u)==1 else 0.
  for T in sorted(set([min(H,L),min(H,L*sqrt(log(2*L))),min(H,L*log(2*L))])):
   @lru_cache(None)
   def sib(x,u):return int(par(x,u)*T>=H)
   total=union=multi=byrow=absdup=0.
   count=hits=dup=0
   pos=[0.]*6
   for y in range(X-H,isqrt(3*X*X)+1):
    m=bisect_right(S,y+h)
    A=S[bisect_right(S,y):m]
    B=S[m:bisect_right(S,y+H)]
    if min(len(A),len(B))<2:continue
    r={x:sum(M(x,u) for u in B) for x in A}
    c={u:sum(M(x,u) for x in A) for u in B}
    G=sum(r.values())
    local=[0.]*6
    for i,k in permutations(A,2):
     if sib(i,k):local[0]+=r[i]*r[k]-sum(M(i,j)*M(k,j) for j in B)
    for j,l in permutations(B,2):
     if sib(j,l):local[1]+=c[j]*c[l]-sum(M(i,j)*M(i,l) for i in A)
    for i in A:
     for j in B:
      if not sib(i,j):continue
      v=M(i,j)
      local[2]+=v*(G-r[i]-c[j]+v)
      local[4]+=(r[i]-v)*(c[j]-v)
    local[3]=local[2]
    local[5]=local[4]
    direct=[0.]*6
    for i,k in permutations(A,2):
     for j,l in permutations(B,2):
      v=M(i,j)*M(k,l)
      if not v:continue
      flags=[sib(i,k),sib(j,l),sib(i,j),sib(k,l),sib(i,l),sib(k,j)]
      n=sum(flags)
      total+=v
      count+=1
      if n:
       hits+=1
       dup+=n>1
       union+=v
       multi+=n*v
       absdup+=(n-1)*abs(v)
       for a,b in enumerate(flags):direct[a]+=v*b
    assert max(abs(a-b) for a,b in zip(local,direct))<1e-8
    byrow+=sum(local)
    pos=[a+b for a,b in zip(pos,local)]
   assert abs(multi-byrow)<1e-6 and abs(multi-union)<=absdup+1e-6
   print(X,H,mode,T,count,hits,dup,*[x/(X*h*h) for x in [total,union,total-union,multi,absdup,*pos]],sep=',',flush=True)
print('X,H,signs,T,active,hits,multiple,total,union,residual,withMultiplicity,absoluteExcess,left,right,edge1,edge2,opposite1,opposite2')
for X,H in [(25000,10),(160,16),(1800,48),(640,24),(1800,32),(3000,40)]:check(X,H)
for X,H,x,u,v in [(1000,100,1189,1271,1247),(3000,120,3017,3031,3073)]:
 L=log(X)
 T=min(H,L*log(2*L))
 assert H**3<=X**2 and X<x<max(u,v)<=isqrt(3*X*X) and max(u,v)-x<H
 for y in (x,u,v):
  assert gcd(y,6)==1 and all(y%(p*p) for p in fac(y))
 a,b=gcd(x,u),gcd(x,v)
 for t,y in [(a,u),(b,v)]:
  assert H<=t*T and x//t in fac(x) and y//t in fac(y)
  assert X<H*(x//t)<=2*X*T
 assert (a==b)==(X==3000)
 if a!=b: assert x%((x//a)*(x//b))==0
