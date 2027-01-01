"""Exact sliding-window statistics. Requires NumPy. Redirect stdout to grid207.csv."""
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
w.writerow('n mode hits short_hits width starts S4 ordered_distinct Q_den fixed_t fixed_count opt_t opt_count fixed_bound opt_bound'.split())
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
  p=u=short=prev=0
  for i,x in zip(sites,g[sites]):
   u+=int(x)
   if abs(u)==h:
    p+=1;short+=int(i+1-prev<H)
    prev=i+1;u=0
  S=np.r_[0,np.cumsum(g,dtype=np.int64)]
  D=np.r_[0,np.cumsum(g*g,dtype=np.int64)]
  budget=(h-1)//2
  dp={0:(0,[])}
  rows=[]; fixed=0
  for k in range(J.bit_length()):
   L=J>>k
   X=S[L:]-S[:-L];d=D[L:]-D[:-L]
   if not len(X):continue
   # Sum via histograms so the fourth powers and totals cannot overflow.
   hist=np.bincount(abs(X))
   s4=sum(int(c)*i**4 for i,c in enumerate(hist) if c)
   def safe(v):
    size=min(len(v),(2**63-1)//max(1,abs(int(v.min())),abs(int(v.max()))))
    return sum(int(v[i:i+size].sum()) for i in range(0,len(v),size))
   Q=s4-safe((6*d-8)*X**2)+safe(3*d**2-6*d)
   assert Q%24==0 and s4<=2*Q+42*n*L**2
   if L<=16 and n==1000:
    import itertools
    assert Q==24*sum(sum(int(a*b*c*e) for a,b,c,e in itertools.combinations(g[i:i+L],4)) for i in range(len(X)))
   t=h*9**k//(20*10**k)
   tail=np.cumsum(hist[::-1])[::-1]
   cost=lambda b:int(tail[b+1]) if b+1<len(tail) else 0
   fixed+=cost(t)*(J//L)
   nd={}
   for b in range(min(budget,len(hist)-1)+1):
    z=cost(b)*(J//L)
    for spent,(v,path) in dp.items():
     if b+spent<=budget and (b+spent not in nd or v+z<nd[b+spent][0]):
      nd[b+spent]=(v+z,path+[(b,cost(b))])
   dp=nd
   rows.append([n,mode,p,short,L,len(X),s4,Q,n*L**2,t,cost(t)])
  opt,path=min(dp.values())
  assert short*J<=min(opt,fixed)
  for row,(b,c) in zip(rows,path):w.writerow(row+[b,c,F(fixed,J),F(opt,J)])
