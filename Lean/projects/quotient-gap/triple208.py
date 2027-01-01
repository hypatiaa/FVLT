"""Exact sliding-window statistics. Requires NumPy. Redirect stdout to triple208.csv."""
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
w.writerow('n mode L M D mixed denominator composite_owned T residual'.split())
for n in sizes:
 h=round(n**(1/3))
 assert h**3==n
 H=h*h
 J=1<<((H-1).bit_length()-1)
 f=mu[n+1:isqrt(3*n*n)+1]
 sites=np.flatnonzero(f)
 for mode in ['actual','permuted','cluster']:
  g=f.copy()
  if mode=='permuted':g[sites]=np.random.default_rng(n).permutation(f[sites])
  if mode=='cluster':
   g[sites[:H]]=1
   g[sites[H:]]=1-2*(np.arange(len(sites)-H)%2)

  for L in [h,h*h//2,h*h-1]:
   L=1<<(L.bit_length()-1)
   d={}
   for j in sites:
    a=int(j)+1+n
    b=a
    q=1
    while q**4<L**3:
     z=int(hi[b])
     assert z>1
     q*=z
     b//=z
    assert int(mu[q])*int(mu[b])==int(f[j])
    d[int(j)]=q
   v={}
   def change(i,sg):
    q=d[i]
    a=v.get(q,0)
    v[q]=a+sg*int(g[i])
    global cube
    cube+=v[q]**3-a**3
    return v[q]**4-a**4
   cube=T=m=D=V=x=0
   for i,y in enumerate(g):
    x+=int(y)
    if y:V+=change(i,1)
    if i>=L:
     x-=int(g[i-L])
     if g[i-L]:V+=change(i-L,-1)
    if i>=L-1:
     m+=x**4
     D+=V
     T+=x*cube
     if i in [L-1,len(g)-1]:
      assert V==sum(u**4 for u in v.values())
   assert 0<=D<=8*n*L**2
   w.writerow([n,mode,L,m,D,m-D,n*L**2,sum(hi[q]!=q for q in d.values()),T,m-4*T+3*D])
