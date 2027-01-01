from math import gcd,isqrt
from random import Random
S=10**9
print('X,L,b,T,J,R,mode,raw,paired2,oneway,variation2,variation1')
for h in (12,24,48):
 X=h**3;L=h*h//2;end=isqrt(3*X*X)
 for T in (8,24):
  R=4*h*T;N=R+T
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
   for J in (1,X//L):
    A=[0,0];B=[0,0];C=[0,0];V=D=0
    for t in range(1,T+1):
     def F(r):
      if r<=0:return 0
      v=max(0,min(L*(r+t),u*r,b*t,(L+u)*r-(b-L)*t))
      assert v==max(0,min(b*(r+t),(b+u)*r)-max((b-L)*(r+t),b*r))
      return S*v//(r*(r+t))
     f=[F(i) for i in range(-J,R+J+1)]
     cost=0
     for r in range(1-J,R+1):
      k=f[r+J]; y=f[r+2*J];z=f[r] if r>=0 else 0
      cost+=abs(y+z-2*k);D+=abs(y-k)
      if r<=0 or gcd(r,t)!=1:continue
      for i,W in enumerate((w,g)):
       v=W[r]*W[r+t];A[i]+=k*v;B[i]+=(y+z)*v;C[i]+=y*v
     assert (cost-4*(R+J))*X**2*t**2<=192*S*J**2*L**3
     V+=cost
    for i,mode in enumerate(('actual','shuffle')):
     assert abs(B[i]-2*A[i])<=V*S*S and abs(C[i]-A[i])<=D*S*S
     print(X,L,b,T,J,R,mode,A[i],B[i],C[i],V,D,sep=',')
