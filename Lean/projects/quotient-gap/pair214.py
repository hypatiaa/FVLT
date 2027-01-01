"""Integer checks on ordered pairs, three sign assignments. Python 3."""
from itertools import combinations,permutations
from collections import defaultdict
from math import gcd
from random import Random
import csv,sys
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow("X H shift signs sites forbidden double S G primeSquare productSquare correction disjoint brute".split())
limit=524288+11000
pr=[[] for _ in range(limit+1)]
for i in range(2,limit+1):
 if not pr[i]:
  for j in range(i,limit+1,i):pr[j].append(i)
def f(x):
 return 0 if gcd(x,6)>1 or any(x%(p*p)==0 for p in pr[x]) else (-1)**len(pr[x])
for X in (512,8192,524288):
 for H in (48, int(round(X**(2/3)))):
  while H**3>X**2:H-=1
  for shift in (0,H//2):
   y=X+shift
   assert (y+H)**2<=3*X*X
   xs=[x for x in range(y+1,y+H+1) if f(x)]
   ps={x:[p for p in pr[x] if p**8>H**3 and p<=H] for x in xs}
   pairs={x:[p*q for p,q in combinations(ps[x],2) if p*q<=H] for x in xs}
   bad=double=0; adjacent={x:[] for x in xs}
   for x,z in combinations(xs,2):
    m=sum(p**8>H**3 for p in pr[gcd(x,z)])
    assert m<=2
    if m:
     bad+=2;double+=2*(m==2)
     adjacent[x].append(z);adjacent[z].append(x)
   for mode in ('actual','shuffle','cluster'):
    a=list(map(f,xs))
    if mode=='shuffle':Random(X+shift+H).shuffle(a)
    if mode=='cluster':a.sort()
    F=dict(zip(xs,a));S=sum(a);n=len(a)
    r={x:F[x]*(S-F[x]-sum(F[z] for z in adjacent[x])) for x in xs}
    G=sum(r.values());C=4*sum(v*v for v in r.values())-2*(n*(n-1)-bad)
    D=G*G-C
    def blocks(keys):
     b=defaultdict(int)
     for x in xs:
      for d in keys[x]:b[d]+=F[x]
     if mode=='actual':
      for d,u in b.items():
       assert u==sum(f(t)*f(d) for t in range(y//d+1,(y+H)//d+1) if gcd(t,d)==1)
     return sum(v*v for v in b.values()),sum(map(len,keys.values()))
    A,a0=blocks(ps);B,b0=blocks(pairs)
    assert S*S==G+n+A-a0-B+b0
    check=''
    if n<=19:
     check=sum(F[x]*F[z]*F[u]*F[v] for x,z,u,v in permutations(xs,4) if z not in adjacent[x] and v not in adjacent[u])
     assert D==check
    out.writerow([X,H,shift,mode,n,bad,double,S,G,A,B,C,D,check])
