# Sage 10.9, run as Python (sage -python junction.py). Consolidated Nucleus scratch replay.
from math import gcd,isqrt,sqrt
from functools import cache
from sage.all import moebius,QQ
import numpy as np
N=2000000
mu=np.array(moebius.range(0,N+1),dtype=np.int32);mu[::2]=0;mu[::3]=0
M=mu.cumsum()
def C(t):return (t+5)//6+(t+1)//6
@cache
def P(t):
 if t<=N:return int(M[t])
 s=1;i=5
 while i<=t:
  v=t//i;j=t//v;s-=(C(j)-C(i-1))*P(v);i=j+1
 return s
def V(t):return P(t)-P(t//2)
def tree(a):
 while len(a)>1:a=[a[i]+a[i+1] for i in range(0,len(a)-1,2)]+(a[-1:] if len(a)%2 else [])
 return a[0] if a else QQ(0)
def run(x,w=None):
 w=w or isqrt(x);y=x//w;assert y<=N
 R=-sum(V(x//m) for m in range(2,w+1) if gcd(m,6)==1)
 L=[];E=[]
 for q in range(1,y+1):
  u=int(mu[q])
  if not u:continue
  c=C(x//q)-C(max(w,x//(2*q)))
  a=QQ(min(x,2*(x-w*q)))/(6*q)
  L.append(-u*a);E.append(u*(a-c))
 l=tree(L);e=tree(E);ab=tree(list(map(abs,E)));j=R+l
 assert j+e==V(x) and ab<=QQ(5)/6*C(x//(2*w))+QQ(4)/3*(C(y)-C(x//(2*w)))
 print(x,w,y,x//(2*w),P(x),P(x//2),V(x),R,*[round(float(t),9) for t in (l,j,e,ab,j/sqrt(x),V(x)/sqrt(x))])
def junction(x,k):
 w=isqrt(k*x);y=x//w
 r=-sum(V(k*x//m)-k*V(x//m) for m in range(2,w+1) if gcd(m,6)==1)
 l=tree([int(mu[q])*QQ(k*max(0,min(x,2*(x-w*q)))-max(0,min(k*x,2*(k*x-w*q))))/(6*q) for q in range(y//2+1,k*x//w+1) if mu[q]])
 def err(t):
  return tree([int(mu[q])*(QQ(min(t,2*(t-w*q)))/(6*q)-C(t//q)+C(max(w,t//(2*q)))) for q in range(1,t//w+1) if mu[q]])
 e=err(k*x)-k*err(x);d=V(k*x)-k*V(x);assert r+l+e==d
 print(x,k,w,r,round(float(l),7),round(float(r+l),7),round(float(e),7),d)
def blocks(x,k):
 h=isqrt(k*x);a=mu[1:h+1].astype(np.int64);ii=np.nonzero(a)[0]+1
 def D(z):return C(z)-C(z//2)
 g=np.zeros(1<<(h-1).bit_length(),dtype=np.int64);leaf=0;short=diag=0
 for j,d in enumerate(ii):
  n=d*ii[j:];u=(D(k*x//n)-k*D(x//n))*a[d-1]*a[ii[j:]-1];b=np.searchsorted(n,h,side='right')
  short+=2*int(u[:b].sum())-(int(u[0]) if b else 0);diag+=int(u[0]) if not b else 0
  v=u[max(1,b):];g[d-1]=v.sum();leaf+=int(v@v)
 assert short+diag+2*int(g.sum())==k*V(x)-V(k*x)
 first=int(g@g)-leaf;pos=0;mx=0
 while len(g)>4:
  inc=2*int(g[::2]@g[1::2]);pos+=max(0,inc);mx=max(mx,inc);g=g[::2]+g[1::2]
 print(x,k,short,diag,first,pos,mx,g.tolist(),int(g.sum()))
for x in (200000,73791943,100000000,200000000,500000000,1000000000,10000000000,70750000000):run(x)
for x in (200000,73791943,1000000000):
 for k in (2,3):junction(x,k);blocks(x,k)
x=73791943;total=0
for lo in range(x//2+1,x+1,500000):
 block=np.array(moebius.range(lo,min(x+1,lo+500000)),dtype=np.int8)
 total+=int(block[(1-lo)%6::6].sum()+block[(5-lo)%6::6].sum())
print('direct band',x,total);assert total==V(x)
