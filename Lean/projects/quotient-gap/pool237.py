from math import gcd,isqrt
from random import Random
from collections import Counter
print('X,L,b,P,T,M0,H,actual,shuffle,central,tailCount,smoothedH2,chargeH2,peak')
for h in (12,24,48):
 X=h**3;L=h*h;end=isqrt(3*X*X)
 mu=[1]*(end+20);seen=set()
 for p in range(2,len(mu)):
  if p in seen:continue
  for n in range(p,len(mu),p):
   seen.add(n);mu[n]*=-1
   if n%(p*p)==0:mu[n]=0
 w=[v if gcd(n,6)==1 else 0 for n,v in enumerate(mu)]
 for b in (X+L,end-L//3):
  u=min(L,end-b)
  g=w[:];pos=[i for i in range(b-L+1,b+u+1) if w[i]]
  z=[w[i] for i in pos];Random(X+b).shuffle(z)
  for i,v in zip(pos,z):g[i]=v
  for P in (h//2,h,2*h):
   H=max(1,P//8);M0=L//P
   for T in (P//2,P):
    A=B=central=tail=sm=fee=0;peak=0;found=set()
    mult=Counter()
    for m in range(1,2*L+1):
     if not w[m]:continue
     v=b//m
     inside=M0<=2*m and m<=2*M0
     if inside:
      for r in range(v-P+1,v+P+1):
       M=1<<(m.bit_length()-1)
       mult[M,r]+=1
       assert (mult[M,r]-1)*X<=8*M*M*P
       peak=max(peak,mult[M,r])
     edges=[(r,s) for r in range(max((b-L)//m+1,v-T+1),v+1)
            for s in range(v+1,min((b+u)//m,r+T)+1)]
     for r,s in edges:
      if gcd(r,s)!=1:continue
      x,y=m*r,m*s
      if not w[x]*w[y]:continue
      assert (x,y) not in found and gcd(x,y)==m and gcd(m,r*s)==1
      found.add((x,y));A+=w[x]*w[y];B+=g[x]*g[y]
      if not inside:tail+=1
      else:central+=w[r]*w[s]
     if not inside:continue
     for q in range(1,T+1):
      if not mu[q] or gcd(q,6*m)!=1:continue
      def f(n):return w[n] if n%q==0 and gcd(n,m)==1 else 0
      def conv(n):
       if n%q:return 0
       k=n//q;d=1
       while (a:=gcd(k,6*m*q))>1:k//=a;d*=a
       return mu[q]*sum(mu[n//(q*i)] for i in range(1,d+1) if d%i==0)
      avg={}
      for r in range(v-P+1,v+P+H+1):assert f(r)==conv(r)
      for r in range(v-P+1,v+P+1):avg[r]=sum(f(r+i) for i in range(1,H+1))
      raw=sum(f(r)*f(s) for r,s in edges)
      val=sum(avg[r]*avg[s] for r,s in edges)
      cost=4*H**3*((2*P+H)//q+1)
      assert abs(H*H*raw-val)<=cost
      assert 2*abs(val)<=P*sum(a*a for a in avg.values())
      sm+=mu[q]*val;fee+=cost
    direct={(x,y) for x in pos if x<=b for y in pos if y>b and y-x<=T*gcd(x,y)}
    assert direct==found and abs(A-central)<=tail and abs(sm-H*H*central)<=fee
    print(X,L,b,P,T,M0,H,A,B,central,tail,sm,fee,peak,sep=',')
