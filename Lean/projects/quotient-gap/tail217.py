"""Exact incidence and floating weight checks on selected windows, Python 3."""
from itertools import combinations
from math import gcd
from random import Random
import csv,sys
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow('X H beta mode N S dropped labels mismatch endpointQ T F3 D P residual'.split())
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
for X,H in [(350,45),(80758,280),(512,64),(4096,64),(14720,120),(25427,120),(50000,180),(65536,64)]:
 a,b=(7,8) if H*H<=X else (1,2)
 xs=sites(X,H);E=edges(xs,H,a,b);z=max(13,(log(X)/100)**2)
 base=list(map(f,xs));sh=base.copy();Random(X+H).shuffle(sh)
 labels={x:[p for p in pr[x] if p>z] for x in xs}
 assert all(f(x)==-f(x//p) and gcd(p,x//p)==1 for x in xs for p in labels[x])
 for mode,F in zip(('actual','shuffle','cluster'),(base,sh,sorted(base))):
  w={x:t*fsum(log(p) for p in labels[x])/log(X) for x,t in zip(xs,F)}
  wrong=sum(t!=-f(x//p) for x,t in zip(xs,F) for p in labels[x])
  ep=0
  for p in range(5,H+1):
   if pr[p]!=[p] or p**b<=H**a:continue
   co=list(range(X//p+1,(X+H)//p+1))
   assert [x for x in xs if x%p==0]==[p*u for u in co if f(u) and u%p]
   ep+=sum(p*q>H for u in co if f(u) and u%p for q in pr[u] if q<=z)
   if mode=='actual':
    l=fsum(w[x] for x in xs if x%p==0)
    r=-fsum(f(u)*fsum(log(q) for q in pr[p*u] if q>z)/log(X) for u in co if u%p)
    assert abs(l-r)<1e-10
  vals=[[] for _ in range(4)]
  for i,j,k,l in combinations(xs,4):
   u,v,t,d,e,h=[int(E[p]>0) for p in combinations((i,j,k,l),2)]
   n=sum((not (u or h),not (v or e),not (t or d)))
   vals[n].append(24*w[i]*w[j]*w[k]*w[l])
  A=list(map(fsum,vals))
  T,B,C,D=(fsum(v**k for v in w.values()) for k in range(1,5))
  poly=T**4-6*B*T*T+3*B*B+8*C*T-6*D
  R={x:0. for x in xs};sq=0.
  for (x,y),p in E.items():
   if not p:
    v=w[x]*w[y];R[x]+=v;R[y]+=v;sq+=2*v*v
  P=fsum(R.values())**2-4*fsum(v*v for v in R.values())+2*sq
  err=max(abs(poly-sum(A)),abs(A[3]-3*P+2*poly-2*A[0]-A[1]))
  assert err<1e-7
  out.writerow([X,H,str(a)+'/'+str(b),mode,len(xs),sum(F),sum(not v for v in labels.values()),sum(map(len,labels.values())),wrong,ep,*[format(v,'.10g') for v in (T,A[3],poly,P,err)]])
