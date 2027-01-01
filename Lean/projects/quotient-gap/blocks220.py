"""Integer-start sharp-window control. Python 3, NumPy. Not the continuous taper."""
from itertools import combinations,product
from math import gcd,isqrt,log,prod
from random import Random
import numpy as np
def factors(n):
 r=[]
 for p in range(2,isqrt(n)+1):
  if n%p==0:
   r.append(p)
   while n%p==0:n//=p
 if n>1:r.append(n)
 return r
def check(X,H):
 assert H**3<=X**2
 U=isqrt(3*X**2)
 A={x:factors(x) for x in range(X+1,U+1) if gcd(6,x)==1}
 A={x:ps for x,ps in A.items() if max(ps)>13 and all(x%(p*p) for p in ps)}
 signs=[(-1)**len(ps) for ps in A.values()]
 z=dict(zip(A,signs))
 Random(X+H).shuffle(signs)
 ctrl=dict(zip(A,signs))
 N=3*H
 modes=np.arange(-N//2,N//2)
 assert len(modes)==N
 freq=modes+.25
 coeff=np.exp(-2j*np.pi*np.outer(freq,np.arange(1,H+1))/N).sum(axis=1)/N
 def waves(t):return coeff*np.exp(2j*np.pi*freq*t/N)
 wave=[waves(t) for t in range(2*H+1)]
 out=np.zeros((2,4),complex)
 n=live=0
 for a in range(X,U,H):
  for xs in combinations([x for x in A if a<x<=a+2*H],4):
   if xs[0]>a+H:continue
   if any(p**(8 if H*H<=X else 2)>H**(7 if H*H<=X else 1)
          for x,y in combinations(xs,2) for p in factors(gcd(x,y))):continue
   w=24*sum(prod(log(p)/log(X) for p in qs)
            for qs in product(*[[p for p in A[x] if p>13] for x in xs]) if len(set(qs))==4)
   if not w: continue
   n+=1
   count=max(0,H-xs[-1]+xs[0])
   live+=int(count>0)
   assert count==sum(all(1<=(x-y)%N<=H for x in xs) for y in range(a-H,a+2*H))
   v=[wave[x-a] for x in xs]
   poly=np.convolve(np.convolve(v[0],v[1]),np.convolve(v[2],v[3]))*N
   pure=poly[2*N-1]
   folded=poly[N-1::N].sum()
   assert abs(folded-count)<1e-9
   for i,s in enumerate((z,ctrl)):
    out[i]+=w*prod(s[x] for x in xs)*np.array([count,pure,folded-pure,folded])
 assert live and np.max(abs(out[:,0]-out[:,3]))<1e-7
 for name,row in zip(('actual','shuffle'),out):
  print(X,H,name,n,live,*[round(v,9) for v in (row[0].real,row[1].real,row[1].imag,row[2].real,row[2].imag,abs(row[3]-row[0]))],sep=',')
print('X,H,signs,owned,live,direct,diagonalRe,diagonalIm,aliasesRe,aliasesIm,absError')
for X,H in [(160,24),(512,36),(900,48),(2000,60)]:check(X,H)
