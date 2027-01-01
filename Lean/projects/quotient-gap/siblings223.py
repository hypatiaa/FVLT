"""Python 3, standard library. Exact geometry, rational sieve checks, floating logs."""
from fractions import Fraction as F
from itertools import combinations,permutations
from math import gcd,lcm,isqrt,prod,log
from random import Random
from functools import lru_cache
def factors(n):
 out=[]
 for p in range(2,isqrt(n)+1):
  if n%p==0:
   out.append(p)
   while n%p==0:n//=p
 if n>1:out.append(n)
 return out
for k in [1,2,6,30,210]:
 for j in [1,2]:
  D=[d for d in range(1,70) if gcd(d,2*k)==1 and prod(factors(d))==d]
  f={d:F(j**len(factors(d)),d) for d in D}
  g={d:prod((F(j,p-j) for p in factors(d)),start=F(1)) for d in D}
  G=sum(g.values())
  mu=lambda d:(-1)**len(factors(d))
  W={d:sum(mu(r//d)*mu(r)*g[r] for r in D if r%d==0)/(f[d]*G) for d in D}
  assert W[1]==1 and all(abs(W[d])<=d for d in D)
  assert sum(W[a]*W[b]*f[a]*f[b]/f[gcd(a,b)] for a in D for b in D)==1/G
def run(X,H):
 h=H//2
 assert 2*h==H and H**3<=X**2 and H**10>X and H<5**10
 U=isqrt(3*X**2)
 fac={x:factors(x) for x in range(X+1,U+1) if gcd(x,6)==1}
 sites=[x for x,ps in fac.items() if prod(ps)==x]
 signs=[(-1)**len(fac[x]) for x in sites]
 real=dict(zip(sites,signs))
 Random(X).shuffle(signs)
 ctrl=dict(zip(sites,signs))
 L=log(X)
 @lru_cache(None)
 def weight(x,u):
  if gcd(x,u)>1:return 0
  return prod(sum(log(p) for p in fac[v] if p*p>L)/L for v in (x,u))
 @lru_cache(None)
 def parent(x,u):
  d=gcd(x,u)
  return d if x//d in fac[x] and u//d in fac[u] else 0
 def score(a,b):
  g=gcd(a,b)
  return max(a*b*g**.5,g**3)
 tot=paid=shuf=0.
 counts=[0]*5
 for i,x in enumerate(sites):
  end=i+1
  while end<len(sites) and sites[end]<x+H:end+=1
  for v,u,w in combinations(sites[i+1:end],3):
   length=max(0,min(x,u-h)-max(v-h,w-H))
   if not length:continue
   if X==160:
    assert length==sum(y<x<v<=y+h<u<w<=y+H for y in range(x-h,x))
   W=2*length*(weight(x,u)*weight(v,w)+weight(x,w)*weight(v,u))
   if not W: continue
   counts[0]+=1
   s=real[x]*real[v]*real[u]*real[w]
   tot+=s*W
   matches=[(a,b) for a,b in [(parent(x,v),parent(u,w)),(parent(x,u),parent(v,w)),(parent(x,w),parent(v,u))] if a*b]
   if not matches:continue
   assert s==1
   counts[1]+=1
   counts[2]+=len(matches)>1
   val=max(score(a,b) for a,b in matches)
   if val*L*L>=H*H:
    counts[3]+=1
    paid+=W
    shuf+=W*ctrl[x]*ctrl[v]*ctrl[u]*ctrl[w]
   counts[4]+=val*L>=H*H
 print(X,H,*counts,*(v/(X*h*h) for v in [tot,paid,tot-paid,shuf]),sep=',',flush=True)
print('X,H,activeSets,siblings,multipleMatch,linearBudget,logSaving,total,paid,rest,shuffledPaid')
for args in [(160,16),(640,32),(2700,48),(6000,64),(16000,48)]:run(*args)
