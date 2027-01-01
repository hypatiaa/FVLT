"""Python 3 and numpy. Exact rational edge values and floating Fourier sums."""
import numpy as np
from math import comb,factorial,ceil,log2
from fractions import Fraction as Q
from itertools import product
print('H,k,L,l1,edgeFraction,exact,pen,absError')
for H in (1,16,120,1024,10000):
 k=ceil(3*log2(2*H))
 assert 2**(k-1)<(2*H)**3<=2**k
 L=40000*k
 m=np.arange(1,L+1,dtype=float)
 d=.0001
 c=-d*np.sinc(m*d)*np.sinc(m*d/2)*np.sinc(m*d/(2*k))**k
 mass=1-d+2*np.abs(c).sum()
 assert mass<4
 for a in map(Q,['0','1/4','1/2','3/4','1']):
  # CDF of k unit boxes and one box of width k
  exact=sum((-1)**(j+i)*comb(k,j)*max(2*k*a-j-i*k,0)**(k+1)
            for i,j in product(range(2),range(k+1)))*Q(1,k*factorial(k+1))
  v=1-d+2*np.sum(c*np.cos(2*np.pi*m*d*float(a)))
  err=abs(float(exact)-v)
  assert err<1e-12+1/(4*H**3)
  print(H,k,L,mass,a,exact,v,err,sep=',')
