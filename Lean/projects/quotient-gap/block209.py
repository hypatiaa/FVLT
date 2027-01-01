"""Exact sliding-window statistics. Requires NumPy. Redirect stdout to block209.csv."""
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
w.writerow('n mode L M denominator Pmax E22 E211 Q Qplus D E31 repeated_sites max_group tail_count tail_M tail_Q components disjoint first_start last_start max_disjoint_Q selected_count'.split())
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

   k=max(1,L.bit_length()-1)
   A=(L+k-1)//k
   owner={}
   for j in sites:
    a=int(j)+1+n
    b=a
    p=int(hi[a])
    if p>A:q=p;b//=p
    else:
     q=1
     while 8*q<=L:
      z=int(hi[b])
      assert z>1
      q*=z
      b//=z
    assert int(mu[q])*int(mu[b])==int(f[j])
    owner[int(j)]=q
   v={};pop={}
   def change(i,sg):
    global P,T,D,rep,mx
    q=owner[i]
    a=v.get(q,0)
    b=a+sg*int(g[i])
    v[q]=b
    P+=b*b-a*a
    T+=b**3-a**3
    D+=b**4-a**4
    r=pop.get(q,0)
    pop[q]=r+sg
    mx=max(mx,r+sg)
    rep+=(r+sg if r+sg>=2 else 0)-(r if r>=2 else 0)
   P=T=D=x=rep=mx=0
   states=[(0,0)]*L;best=(0,0)
   large=Mtail=Qtail=components=disjoint=first=last=end=0
   m=d=pair=triple=other=Q=positive=peak=mass=0
   for i,y in enumerate(g):
    x+=int(y)
    if y:change(i,1)
    if i>=L:
     x-=int(g[i-L])
     if g[i-L]:change(i-L,-1)
    if i>=L-1:
     u=x**4
     z=u-6*P*x*x+3*P*P+8*x*T-6*D
     assert P<=24*L and u-114*P*P<=2*z<=2*u+6*P*P
     if n==1000 and i in [L-1,len(g)//2,len(g)-1]:
      from itertools import combinations
      wv=[a for a in v.values() if a]
      assert z==24*sum(a*b*c*d0 for a,b,c,d0 in combinations(wv,4))
      assert 6*(P*x*x-P*P-2*x*T+2*D)==12*sum(a*a*b*c for j,a in enumerate(wv) for b,c in combinations(wv[:j]+wv[j+1:],2))
     old=states[i%L]
     if x*x>16*P:
      best=max(best,(old[0]+z,old[1]+1))
      assert 4*z>=u
      start=n+i-L+2
      if not first:first=start
      if not last or start>=last+L:components+=1
      if start>end:disjoint+=1;end=start+L-1
      last=start
      large+=1;Mtail+=u;Qtail+=z
     else:assert z<=259*P*P
     states[i%L]=best
     m+=u;d+=D;triple+=4*(x*T-D)
     pair+=3*(P*P-D)
     other+=6*(P*x*x-P*P-2*x*T+2*D)
     Q+=z;positive+=max(0,z);peak=max(peak,P);mass+=rep
   assert m==d+triple+pair+other+Q
   w.writerow([n,mode,L,m,n*L**2,peak,pair,other,Q,positive,d,triple,mass,mx,large,Mtail,Qtail,components,disjoint,first,last,*best])
