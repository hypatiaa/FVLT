"""Python 3 and NumPy. Cells anchored at X. Signed totals use floating logs and phases."""
import numpy as np
from math import gcd,isqrt,log
from itertools import combinations
from random import Random
def run(X,H):
 U=isqrt(3*X**2)
 assert H**3<=X**2 and H%64==0
 fac=[[] for _ in range(U+1)]
 for p in range(2,U+1):
  if not fac[p]:
   for j in range(p,U+1,p):fac[j].append(p)
 xs=np.array([x for x in range(X+1,U+1) if gcd(6,x)==1 and all(x%(p*p) for p in fac[x])])
 primes=[{p for p in fac[x] if p*p>log(X)} for x in xs]
 w=np.array([sum(log(p) for p in ps)/log(X) for ps in primes])
 signs=[(-1)**len(fac[x]) for x in xs]
 ctrl=signs.copy()
 Random(X).shuffle(ctrl)
 z=np.array([signs,ctrl])
 assert np.allclose(z[0],[-(-1)**len(fac[x//min(fac[x])]) for x in xs])
 # For every possible pair check the two masks against inclusion-exclusion.
 edges={}
 doubles=0
 for i,x in enumerate(xs):
  for j in range(i+1,len(xs)):
   if xs[j]-x>=H:break
   both=primes[i]&primes[j]
   large=[p for p in fac[gcd(x,xs[j])] if p**5>H**2]
   k=len(large)
   assert k<=2
   doubles+=k==2
   t=w[i]*w[j]-sum((log(p)/log(X))**2 for p in both)
   direct=sum(log(p)*log(q) for p in primes[i] for q in primes[j] if p!=q and not k)/log(X)**2
   assert abs(direct-t*(1-k+k*(k-1)//2))<1e-12
   edges[i,j]=direct
 D=H/128
 # integer and half-integer endpoints, integrate analytically
 totals=np.zeros((2,5))
 for idx in range(-128,int((U-X)/D)+1):
  a=X+idx*D
  b=a+D
  c=a+D/2
  def wave(l,r):
   return (r-l)/D*np.sinc((r-l)/(6*H))*np.exp(1j*np.pi*((l+r)/2-c)/(3*H))
  lo,hi=np.searchsorted(xs,[a,b+H],side='right')
  ar=xs[lo:hi]
  if not len(ar):continue
  i,j=np.triu_indices(len(ar),1)
  keep=ar[j]-ar[i]<H
  i,j=i[keep],j[keep]
  E=np.array([edges[lo+u,lo+v] for u,v in zip(i,j)])
  l=np.maximum(a,ar[j]-H)
  r=np.minimum(b,ar[i])
  coeff=E*wave(l,np.maximum(l,r))
  zz=z[:,lo:hi]
  pair=zz[:,i]*zz[:,j]
  m=pair*coeff
  S=2*m.sum(axis=1)
  rows=np.zeros_like(zz,dtype=complex)
  for line in range(2):
   np.add.at(rows[line],i,m[line])
   np.add.at(rows[line],j,m[line])
  cost=4*(abs(rows)**2).sum(axis=1)-4*(abs(m)**2).sum(axis=1)
  dis=abs(S)**2-cost
  if len(ar)<=18:
   direct=4*sum((m[:,k]*np.conj(m[:,(i!=u)&(j!=u)&(i!=v)&(j!=v)].sum(axis=1)) for k,(u,v) in enumerate(zip(i,j))),np.zeros(2,complex))
   assert np.max(abs(direct-dis))<1e-8
  raw=np.zeros(2)
  check=np.zeros(2,complex)
  for start in range(int(2*a),int(2*b)):
   y=start/2
   active=(ar>y)&(ar<=y+H)
   raw+=(zz[:,active].sum(axis=1)**4)*.5/D
   check+=2*(pair*(E*active[i]*active[j])).sum(axis=1)*wave(y,y+.5)
  assert np.max(abs(check-S))<1e-9
  totals+=np.stack([raw,abs(S)**2,cost,dis,S.imag**2],axis=1)*D/(X*H**2)
 for name,t in zip(('actual','shuffle'),totals):
  print(X,H,name,len(xs),doubles,*t,sep=',',flush=True)
print('X,H,mode,sites,doubleConflicts,raw,projected,overlap,disjoint,imagPower')
for args in [(640,64),(1800,128),(3000,192),(5400,256),(5800,320)]:run(*args)

# Exact two conflicts plus a common selected label. Use the original threshold.
from math import isqrt
X,H=47176834,116631
def prime(p):return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
assert all(prime(p) for p in (5,107,109,809,811))
x,y=(5*107*109*t for t in (809,811))
assert X<x<y<=X+H and H**3<=X**2 and (X+H)**2<=3*X**2
assert gcd(x,y)==5*107*109 and 5**5<=H**2<107**5 and X*2**25<5**25
assert (1-2+1)-(1-2+1)==0 and (1-2+1)-(1-2)==1
