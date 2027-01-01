"""Exact sliding-window statistics. Requires NumPy. Redirect stdout to overlap211.csv."""
import numpy as np
from math import isqrt
import csv,sys
from pathlib import Path
sizes=[1000,64000,512000,1000000]
N=2*max(sizes)+2
mu=np.ones(N+1,dtype=np.int8)
hi=np.zeros(N+1,dtype=np.int32)
lo=np.zeros(N+1,dtype=np.int32)
pr=np.ones(N+1,dtype=bool)
for i in range(2,isqrt(N)+1):
    if pr[i]:pr[i*i::i]=False
mu[0]=0
for q in np.flatnonzero(pr[2:])+2:
    mu[q::q]*=-1
    if q*q<=N:mu[q*q::q*q]=0
    hi[q::q]=q
    if q<=isqrt(N):
        v=lo[q::q]
        v[v==0]=q
mu[::2]=0
mu[::3]=0
from fractions import Fraction as F
w=csv.writer(sys.stdout,lineterminator='\n')

from functools import lru_cache
from itertools import combinations
from collections import defaultdict
from math import prod
def polynomial(vertices,adj,sgn):
 # Independence polynomial with signed vertex weights, truncated after degree four.
 @lru_cache(None)
 def solve(v):
  if not v:return (1,0,0,0,0)
  x=max(v,key=lambda j:len(adj[j]&v))
  a=solve(v-{x})
  b=solve(v-adj[x])
  return (1,)+tuple(a[i]+sgn[x]*b[i-1] for i in range(1,5))
 left=set(vertices)
 r=[1,0,0,0,0]
 while left:
  root=left.pop()
  comp={root};todo=[root]
  while todo:
   for x in adj[todo.pop()]&left:
    comp.add(x);todo.append(x);left.remove(x)
  v=solve(frozenset(comp))
  r=[sum(r[j]*v[i-j] for j in range(i+1)) for i in range(5)]
 return 24*r[4]
def inclusion(xs,adj,b):
 out=0
 for mask in range(64):
  edges=[e for j,e in enumerate(combinations(range(4),2)) if (mask>>j)&1]
  used=set(sum((list(e) for e in edges),[]))
  def rec(assign,remaining):
   if not remaining:return 1
   def nb(i):
    return [j for j in assign if tuple(sorted((i,j))) in edges]
   i=max(remaining,key=lambda i:len(nb(i)))
   v=set(xs)
   for j in nb(i):v&=adj[assign[j]]
   return sum(b[x]*rec({**assign,i:x},remaining-{i}) for x in v)
  out+=(-1)**len(edges)*sum(b.values())**(4-len(used))*rec({},used)
 return out
w.writerow('n mode L start sites owner_pairs extra_pairs max_degree A Y Z S Q_owner Q_free'.split())
for n in sizes:
 a=n+1;end=isqrt(3*n*n)
 band=mu[a:end+1]
 sites=np.flatnonzero(band)
 h=round(n**(1/3))
 assert h**3==n
 shuffled=np.random.default_rng(n).permutation(band[sites])
 alt=band.copy();alt[sites]=shuffled
 cl=band.copy();cl[sites[:h*h]]=1;cl[sites[h*h:]]=1-2*(np.arange(len(sites)-h*h)%2)
 for L in sorted({1<<(j.bit_length()-1) for j in [h,h*h//2,h*h-1]}):
  K=max(1,L.bit_length()-1)
  cut=(L+K-1)//K
  starts=[a,(a+end-L+1)//2,end-L+1]
  if n==1000000 and L==8192:starts.extend([1175218,1175313,1175397])
  for t in starts:
   xs=[j for j in range(t,t+L) if mu[j]]
   own=defaultdict(set);fams=defaultdict(set)
   for x in xs:
    b=x;q=1
    while b>1:
     p=int(hi[b]);b//=p
     if p>cut:fams[p].add(x)
     if q==1 and p>cut or (int(hi[x])<=cut and 8*q<=L):q*=p
    own[q].add(x)
   adj={x:{x} for x in xs}
   for v in own.values():
    for x in v:adj[x]|=v
   old=sum(len(adj[x])-1 for x in xs)//2
   for p,v in fams.items():
    assert len(set(x%(p*p) for x in v))==len(v)
    for x in v:adj[x]|=v
   deg=[len(adj[x]) for x in xs]
   A=sum(deg);Y=sum(v*v for v in deg);Z=sum(v**3 for v in deg)
   assert A<=24*L
   for mode,g in [('actual',band),('permuted',alt),('cluster',cl)]:
    b={x:int(g[x-a]) for x in xs}
    v=[sum(b[x] for x in y) for y in own.values()]
    S=sum(v);P=sum(j*j for j in v)
    Q0=S**4-6*P*S*S+3*P*P+8*S*sum(j**3 for j in v)-6*sum(j**4 for j in v)
    Q=polynomial(xs,adj,b)
    if n==1000:
     direct=24*sum(prod(b[x] for x in u) for u in combinations(xs,4) if all(y not in adj[x] for x,y in combinations(u,2)))
     assert Q==direct==inclusion(xs,adj,b)
    assert abs(S**4-Q)<=6*A*S*S+16*Y*abs(S)+3*A*A+38*Z
    w.writerow([n,mode,L,t,len(xs),old,(A-len(xs))//2-old,max(deg,default=0),A,Y,Z,S,Q0,Q])
