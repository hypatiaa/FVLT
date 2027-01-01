"""Exact sliding-window statistics. Requires NumPy. Redirect stdout to depth210.csv."""
import numpy as np
from math import isqrt
import csv,sys
from pathlib import Path
sizes=[1000000]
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

from collections import defaultdict
from math import gcd
from fractions import Fraction
n=1000000
L=8192
A=(L+12)//13
owners=defaultdict(list)
for x in range(1175218,1175397+L):
 if not mu[x]:continue
 p=int(hi[x])
 q=p
 if p<=A:
  while 8*q<=L:q*=int(hi[x//q])
 owners[q].append(x)
w.writerow('start sites groups pairs prime_tests collisions E_diagonal E_coherent S Q max_gap_quotient aligned_S aligned_Q'.split())
peak=0
for a in range(1175218,1175398):
 U=T=collisions=t=d=P=S=test=pairs=sites=groups=0
 ex=0
 for q,xs in owners.items():
  b=[x for x in xs if a<=x<a+L]
  if not b:continue
  v=sum(int(mu[x]) for x in b)
  D=len(b)
  U+=abs(v);T+=abs(v)**3
  S+=v;P+=v*v;t+=v**3;d+=v**4;sites+=D;groups+=1
  if D<2:continue
  u=q
  while u>1:
   p=int(hi[u]);u//=p
   collisions+=D-len({x%(p*p) for x in b})
   assert collisions==0
   # Sum normalized Ramanujan readings by exact pair kernels.
   k=sum((p-1 if (x-y)%(p*p)==0 else -1)*int(mu[x])*int(mu[y]) for x in b for y in b)
   assert k==p*D-v*v
   test+=1
  for j,y in enumerate(b):
   for x in b[:j]:
    assert gcd(q,(y-x)//q)==1
    pairs+=1
    ex=max(ex,(y-x)//q)
 Q=S**4-6*P*S*S+3*P*P+8*S*t-6*d
 assert P<=24*L
 if S*S>16*P:
  w.writerow([a,sites,groups,pairs,test,collisions,sites,P,S,Q,ex,U,U**4-6*P*U*U+3*P*P+8*U*T-6*d])
  peak=max(peak,Q)
assert peak==1200793344
