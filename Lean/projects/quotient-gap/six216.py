"""Exhaustive integer checks on selected windows, Python 3."""
from itertools import combinations
from math import gcd
from random import Random
import csv,sys
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow('X H beta mode N S count0 count1 count2 count3 F0 F1 F2 F3 D P wedges paths cycles mixed'.split())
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
 for a,b in [(1,2),(2,3),(5,6)]:
  E=edges(xs,H,a,b)
  m=len(list(mixed(xs,E)))
  base=list(map(f,xs));sh=base.copy();Random(X+H).shuffle(sh)
  rows=[dict(zip(xs,v)) for v in (base,sh,sorted(base))]
  sums=[[0]*7 for _ in rows];counts=[0]*4
  for i,j,k,l in combinations(xs,4):
   u,v,w,d,e,h=[int(E[p]>0) for p in combinations((i,j,k,l),2)]
   n=sum((not (u or h),not (v or e),not (w or d)))
   counts[n]+=24
   A,B,C=u+h,v+e,w+d
   R,T,U=u*h,v*e,w*d
   wedges=A*B+A*C+B*C
   paths=A*(T+U)+B*(R+U)+C*(R+T)
   cycles=R*T+T*U+R*U
   assert (n==1)==wedges-paths+cycles-3*(n==0)
   for t,F in enumerate(rows):
    val=24*F[i]*F[j]*F[k]*F[l]
    sums[t][n]+=val
    for q,z in enumerate([wedges,paths,cycles],4):sums[t][q]+=val*z
  for mode,F,Z in zip(('actual','shuffle','cluster'),rows,sums):
   N=len(xs);S=sum(F.values());D=S**4-(6*N-8)*S*S+3*N*(N-2)
   r={x:0 for x in xs};size=0
   for (x,z),label in E.items():
    if not label:
     r[x]+=F[x]*F[z];r[z]+=F[x]*F[z];size+=2
   P=sum(r.values())**2-4*sum(v*v for v in r.values())+2*size
   assert D==sum(Z[:4]) and Z[3]==3*P-2*D+2*Z[0]+Z[1]
   out.writerow([X,H,str(a)+'/'+str(b),mode,N,S,*counts,*Z[:4],D,P,*Z[4:],m])
for X,H in [(512,64),(4096,64),(65536,64),(14720,120),(25427,120),(50000,180)]:
 window(X,H)
