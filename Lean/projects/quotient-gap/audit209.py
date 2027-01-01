"""Independent checks on PrimeBlock totals, a selected tail and weighted interval scheduling."""
import csv
from pathlib import Path
from math import isqrt
from collections import defaultdict
from bisect import bisect_left
import numpy as np
def rows(name):
 return list(csv.DictReader(Path(name).open()))
for a,b in zip(rows('block209.csv'),rows('triple208.csv'),strict=True):
 assert all(a[k]==b[k] for k in ['n','mode','L','M','denominator'])
 n,L,M,Q,W,c=map(int,[a[k] for k in ['n','L','M','Q','max_disjoint_Q','tail_count']])
 assert M<=4*L*W+147456*n*L**2
 assert W<=int(a['tail_Q'])<=L*W
 assert W<=M+1728*n*L
print('36 full moments and packing budgets matched')
n=1000000
L=8192
end=isqrt(3*n*n)
f=np.ones(end+1,dtype=np.int64)
pmax=np.zeros(end+1,dtype=np.int64)
for p in range(2,end+1):
 if pmax[p]:continue
 f[p::p]*=-1
 pmax[p::p]=p
 if p*p<=end:f[p*p::p*p]=0
f[::2]=0;f[::3]=0
start=n+1
active=np.flatnonzero(f[start:])+start
S=np.r_[0,np.cumsum(f[start:])]
R=np.r_[0,np.cumsum(f[start:]**2)]
A=(L+12)//13
owners=defaultdict(list)
for x in active:
 x=int(x);p=int(pmax[x]);q=p
 while p<=A and 8*q<=L:q*=int(pmax[x//q])
 owners[q].append(x)
# P = occupancy plus twice every unordered signed pair in one family.
change=np.zeros(end-n-L+2,dtype=np.int64)
for xs in owners.values():
 for j,y in enumerate(xs):
  for x in reversed(xs[:j]):
   if y-x>=L:break
   change[max(y-L+1,start)-start]+=2*f[x]*f[y]
   change[min(x,end-L+1)+1-start]-=2*f[x]*f[y]
P=R[L:]-R[:-L]+np.cumsum(change[:-1])
idx=np.flatnonzero((S[L:]-S[:-L])**2>16*P)
starts=[];dp=[0];tot=0
for k in idx:
 x=start+int(k)
 v=defaultdict(int)
 for y in range(x,x+L):
  if f[y]:
   p=int(pmax[y]);q=p
   while p<=A and 8*q<=L:q*=int(pmax[y//q])
   v[q]+=int(f[y])
 e=[1,0,0,0,0]
 for t in v.values():
  for i in range(4,0,-1):e[i]+=t*e[i-1]
 z=24*e[4];tot+=z
 dp.append(max(dp[-1],z+dp[bisect_left(starts,x-L+1)]))
 starts.append(x)
assert (len(starts),starts[0],starts[-1],tot,dp[-1])==(164,1175218,1175397,184196461872,1200793344)
print(len(starts),starts[0],starts[-1],tot,dp[-1])
