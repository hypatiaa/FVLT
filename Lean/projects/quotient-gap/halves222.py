"""Python 3 and NumPy. All integer starts, hence exact start integration for integer endpoints. Floating log shares."""
from math import gcd,isqrt,log
from itertools import combinations,product
import numpy as np
from random import Random
def test(X,H):
 assert H%2==0 and H**3<=X**2 and H**10>X
 h=H//2
 U=isqrt(3*X*X)
 ps=[[] for i in range(U+1)]
 for p in range(2,U+1):
  if not ps[p]:
   for j in range(p,U+1,p):ps[j].append(p)
 sites=np.array([x for x in range(X+1,U+1) if gcd(x,6)==1 and all(x%(p*p) for p in ps[x])])
 actual=[(-1)**len(ps[x]) for x in sites]
 shuffle=actual.copy()
 Random(X+H).shuffle(shuffle)
 sig=np.array([actual,shuffle])
 labels=[[p for p in ps[x] if p*p>log(X)] for x in sites]
 ws=[sum(log(p)/log(X) for p in a) for a in labels]
 for power in [1,4]:
  # power 4 is an alternate check of the first stage mask
  edge=np.zeros((len(sites),H))
  doubles=0
  for i,x in enumerate(sites):
   for j in range(i+1,len(sites)):
    u=sites[j]
    if u-x>=H:break
    bad=[p for p in ps[gcd(x,u)] if p**10>H**power]
    doubles+=len(bad)>=2
    direct=0 if bad else sum(log(p)*log(q)/log(X)**2 for p in labels[i] for q in labels[j] if p!=q)
    inclusion=sum((-1)**k*len(list(combinations(bad,k))) for k in range(len(bad)+1))
    shared=sum((log(p)/log(X))**2 for p in set(labels[i])&set(labels[j]) if p**10<=H**power)
    assert abs(direct-inclusion*(ws[i]*ws[j]-shared))<1e-12
    edge[i,j-i]=direct
  acc=np.zeros((2,8))
  checks=0
  for y in range(X-H,U+1):
   lo,mid,hi=np.searchsorted(sites,[y,y+h,y+H],side='right')
   i,j=np.arange(lo,mid),np.arange(mid,hi)
   A,B=sig[:,i].sum(1),sig[:,j].sum(1)
   M=edge[i[:,None],j-i[:,None]]*sig[:,i,None]*sig[:,None,j]
   C=M.sum((1,2))
   D=C*C-(M.sum(1)**2).sum(1)-(M.sum(2)**2).sum(1)+(M*M).sum((1,2))
   if min(len(i),len(j))>1 and (H==16 or (checks<8 and (y-X)%37==0)):
    direct=sum((2*M[:,a,b]*M[:,c,d] for (a,c) in combinations(range(len(i)),2) for b,d in product(range(len(j)),repeat=2) if b!=d),np.zeros(2))
    assert np.max(abs(direct-D))<1e-8
    checks+=1
   left=sig[:,i]*np.asarray(ws)[i]
   right=sig[:,j]*np.asarray(ws)[j]
   R=left*right.sum(1)[:,None]
   Q=right*left.sum(1)[:,None]
   ref=(R**2).sum(1)+(Q**2).sum(1)
   err=((M.sum(2)-R)**2).sum(1)+((M.sum(1)-Q)**2).sum(1)
   acc+=np.stack([(A+B)**4/4,(A*B)**2,C*C,C*C-D,D,(A*B-C)**2,ref,err],axis=1)
  for label,row in zip(['actual','shuffle'],acc):
   print(X,H,power,label,len(sites),doubles,checks,*(row/(X*h*h)),sep=',',flush=True)
print('X,H,tenths,signs,sites,multiConflicts,checks,wholeFourth,rawCross,maskedSquare,collision,distinct,changeSquare,baseRows,rowError')
for args in [(160,16),(640,64),(1800,128),(5800,320)]:test(*args)
