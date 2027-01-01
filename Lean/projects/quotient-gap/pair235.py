from math import gcd,isqrt
from random import Random
S=10**6
print('X,L,b,T,H,R,mode,base,paired4,oneWay,variation4,variation1')
for h in (12,24,48):
 X=h**3
 L=h*h//2
 end=isqrt(3*X*X)
 for T in (8,24):
  R=4*h*T
  N=R+T+10
  w=[S]*(N+1)
  for p in range(2,N+1):
   if w[p]!=S:continue
   for n in range(p,N+1,p):
    w[n]=0 if p<=3 or n%(p*p)==0 else (1 if w[n]<0 else -1)*(abs(w[n])*p//(p+1))
  g=w.copy()
  pos=[j for j in range(1,N+1) if w[j]]
  signs=[1 if w[j]>0 else -1 for j in pos];Random(X+T).shuffle(signs)
  for j,z in zip(pos,signs):g[j]=z*abs(w[j])
  for b in (X+L,end-L//3):
   u=min(L,end-b)
   K={}
   for r in range(1,R+1):
    for s in range(r+1,r+T+1):
     v=min(b*s,(b+u)*r)-max((b-L)*s,b*r)
     if v>0:K[r,s]=S*v//(r*s)
   for H in (1,4):
    shifts=[(a,c) for a in (-H,H) for c in (-H,H)]
    support={(r+a,s+c) for r,s in K for a,c in shifts+[(0,0),(0,H)]}
    vals=[]
    for r,s in sorted(support):
     k=K.get((r,s),0)
     y=sum(K.get((r-a,s-c),0) for a,c in shifts)
     z=K.get((r,s-H),0)
     vals.append((r,s,k,y,z))
    V=sum(abs(4*k-y) for r,s,k,y,z in vals)
    J=sum(abs(k-z) for r,s,k,y,z in vals)
    for mode,f in [('actual',w),('shuffle',g)]:
     A=B=C=0
     for r,s,k,y,z in vals:
      if min(r,s)<1 or gcd(r,s)!=1:continue
      v=f[r]*f[s]
      A+=v*k;B+=v*y;C+=v*z
     assert abs(4*A-B)<=V*S*S and abs(A-C)<=J*S*S
     print(X,L,b,T,H,R,mode,A,B,C,V,J,sep=',')
