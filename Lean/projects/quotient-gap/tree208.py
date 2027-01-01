"""Exact sliding-window statistics. Requires NumPy. Redirect stdout to tree208.csv."""
import numpy as np
from math import isqrt
import csv,sys
from pathlib import Path
sizes=[1000,64000,512000,1000000,8000000]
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
w.writerow('n mode hits short_hits width bad_cells tree_bound'.split())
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
  p=u=short=prev=0;chosen=set()
  for i,x in zip(sites,g[sites]):
   u+=int(x)
   if abs(u)==h:
    p+=1;short+=int(i+1-prev<H)
    b=int(i)+1
    L=1<<((prev^(b-1)).bit_length())
    key=L,prev//L
    assert key not in chosen
    chosen.add(key)
    prev=b;u=0
  S=np.r_[0,np.cumsum(g,dtype=np.int64)]

  cells=[]
  L=1<<((h-1).bit_length())
  while L<2*len(g):
   j=np.arange(0,len(g),L)
   end=S[np.minimum(j+L,len(g))]
   r=np.maximum(np.maximum.reduceat(S[:-1],j),end)-np.minimum(np.minimum.reduceat(S[:-1],j),end)
   bad=set(map(int,np.flatnonzero(r>=h)))
   assert all(k in bad for l,k in chosen if l==L)
   cells.append((L,len(bad)))
   if L>=len(g):break
   L*=2
  total=sum(v for _,v in cells)
  assert p<=total
  for L,v in cells:w.writerow([n,mode,p,short,L,v,total])
