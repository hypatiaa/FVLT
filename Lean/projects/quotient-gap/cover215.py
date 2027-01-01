"""Exhaustive integer checks on selected windows, Python 3."""
from itertools import combinations
from math import gcd
from random import Random
import csv,sys
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow('X H beta mode N S eligible blocked distinct accepted rejected star triangle paw diamond complete mixed'.split())
limit=70000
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
def mixed(xs,E):
 for i,j,k in combinations(xs,3):
  colors={E[i,j],E[i,k],E[j,k]}
  if 0 not in colors and len(colors)==3:yield i,j,k
def window(X,H):
 xs=sites(X,H)
 for a,b in [(1,2),(2,3)]:
  E=edges(xs,H,a,b)
  m=len(list(mixed(xs,E)))
  base=list(map(f,xs));sh=base.copy();Random(X+H).shuffle(sh)
  rows=[dict(zip(xs,v)) for v in (base,sh,sorted(base))]
  sums=[[0]*7 for _ in rows];counts=[0,0]
  for i,j,k,l in combinations(xs,4):
   u,v,w,d,e,h=[int(E[p]>0) for p in combinations((i,j,k,l),2)]
   ok=(not (u or h),not (v or e),not (w or d))
   choice=next((q for q,z in enumerate(ok) if z),3)
   bad=int(choice==3);counts[bad]+=24
   star=u*v*w+u*d*e+v*d*h+w*e*h
   tri=u*v*d+u*w*e+v*w*h+d*e*h
   paw=u*v*d*(w+e+h)+u*w*e*(v+d+h)+v*w*h*(u+d+e)+d*e*h*(u+v+w)
   diamond=[0,0,0,0,0,1,6][u+v+w+d+e+h]
   full=u*v*w*d*e*h
   assert bad==star+tri-paw+diamond-full
   for t,F in enumerate(rows):
    val=24*F[i]*F[j]*F[k]*F[l]
    for q,z in enumerate([1-bad,bad,star,tri,paw,diamond,full]): sums[t][q]+=val*z
  for mode,F,A in zip(('actual','shuffle','cluster'),rows,sums):
   N=len(xs); S=sum(F.values()); D=S**4-(6*N-8)*S*S+3*N*(N-2)
   assert D==A[0]+A[1]
   out.writerow([X,H,str(a)+'/'+str(b),mode,N,S,*counts,D,*A,m])
for X in [512,4096,65536]:
 window(X,64)
for X in range(2000,65000,120):
 xs=sites(X,120);E=edges(xs,120,1,2)
 if next(mixed(xs,E),None):
  print(X,next(mixed(xs,E)),file=sys.stderr);window(X,120);break
else:raise AssertionError
