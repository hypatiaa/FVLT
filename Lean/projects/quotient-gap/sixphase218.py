"""Exact incidence and floating weight checks on selected windows, Python 3."""
from itertools import combinations
from math import gcd
from random import Random
import csv,sys
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow('X H beta mode N S labels repeatedTerms distinctTerms full projected removed'.split())
limit=90000
pr=[[] for _ in range(limit+1)]
for i in range(2,limit+1):
 if not pr[i]:
  for j in range(i,limit+1,i): pr[j].append(i)
def f(x):
 return 0 if gcd(x,6)>1 or any(x%(p*p)==0 for p in pr[x]) else (-1)**len(pr[x])
def sites(X,H):
 assert H**3<=X**2 and (X+H)**2<=3*X**2
 return [x for x in range(X+1,X+1+H) if f(x)]
def edges(xs,H,a,b):
 E={}
 for x,y in combinations(xs,2):
  ps=[p for p in pr[gcd(x,y)] if p**b>H**a]
  assert len(ps)<=1
  E[x,y]=ps[0] if ps else 0
 return E

from math import log,fsum,prod

from itertools import product
from collections import Counter
def mul(a,b):return a[0]*b[0]-3*a[1]*b[1],a[0]*b[1]+a[1]*b[0]
law=[(4,(2,0)),(3,(1,1)),(1,(-1,1)),(0,(-2,0)),(1,(-1,-1)),(3,(1,-1))]
def moment(k):
 a=b=0
 for n,q in law:
  v=(1,0)
  for _ in range(k):v=mul(v,q)
  a+=n*v[0];b+=n*v[1]
 assert not b and a%12==0
 return a//12
ms=[moment(k) for k in range(5)]
assert ms==[1,1,0,0,0]
for X,H in [(350,45),(512,64),(2040,112),(4096,64),(14720,120),(25427,120),(50000,180)]:
 a,b=(7,8) if H*H<=X else (1,2)
 xs=sites(X,H);E=edges(xs,H,a,b);z=max(13,(log(X)/100)**2)
 lab={x:[p for p in pr[x] if p>z] for x in xs}
 wt={p:log(p)/log(X) for x in xs for p in lab[x]}
 base=list(map(f,xs));sh=base.copy();Random(X+H).shuffle(sh)
 rows=[dict(zip(xs,F)) for F in [base,sh,sorted(base)]]
 counts=[0,0];sums=[[0.,0.] for _ in rows]
 for group in combinations(xs,4):
  if any(E[t] for t in combinations(group,2)):continue
  parts=[0.,0.]
  for tags in product(*(lab[x] for x in group)):
   k=prod(ms[m] for m in Counter(tags).values())
   assert k==int(len(set(tags))==4)
   counts[k]+=24;parts[k]+=24*prod(wt[p] for p in tags)
  for i,row in enumerate(rows):
   sign=prod(row[x] for x in group)
   for k in range(2):sums[i][k]+=sign*parts[k]
 for i,mode in enumerate(['actual','shuffle','cluster']):
  r,d=sums[i]
  out.writerow([X,H,str(a)+'/'+str(b),mode,len(xs),sum(base),sum(map(len,lab.values())),*counts,*[format(t,'.10g') for t in (d+r,d,r)]])
