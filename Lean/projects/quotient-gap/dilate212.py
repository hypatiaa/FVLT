"""Exact endpoint and coefficient checks with floating log moment diagnostics. Python 3."""
from math import log,sqrt,fsum,isqrt,prod
from random import Random
import sys,csv
from collections import defaultdict
sizes=[1000,64000,512000]
limit=isqrt(3*max(sizes)**2)+1
lp=[0]*(limit+1)
for p in range(2,limit+1):
 if not lp[p]:
  for k in range(p,limit+1,p):lp[k]=p
f=[0]*(limit+1)
f[1]=1
for x in range(2,limit+1):
 p=lp[x];b=x//p
 if p>=5 and b%p:f[x]=-f[b]
F=[0]
for x in range(1,limit+1):F.append(F[-1]+f[x])
def factors(x):
 while x>1:
  p=lp[x];yield p;x//=p
def audit(l,r,coeff):
 # l,r are twice the real cuts. Only scaled complete intervals with width >=1 go into the sum.
 for p in range(5,r//2+1):
  if lp[p]!=p:continue
  g=sum(f[a] for a in range(l//(2*p)+1,r//(2*p)+1) if a%p)
  assert -g==coeff.get(p,0)
  total=0;d=p
  while 2*d<=r-l:
   total+=F[r//(2*d)]-F[l//(2*d)]
   d*=p
  tail=sum(f[a] for a in range(l//(2*d)+1,r//(2*d)+1) if a%p)
  assert abs(tail)<=1 and g==total+tail
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow('X H mode starts exact_mismatched_prime_rows M T4 Q A R A_slice R_slice log_ledger_error'.split())
for n in sizes:
 c=round(n**(1/3));assert c**3==n
 N=isqrt(3*n*n)
 sites=[i for i in range(n+1,N+1) if f[i]]
 flip=[f[i] for i in sites];Random(n).shuffle(flip)
 for mode,vals in [('actual',[f[i] for i in sites]),('permuted',flip),('cluster',[1 if j<c*c or (j-c*c)%2==0 else -1 for j in range(len(sites))])]:
  fs={i:tuple(factors(i)) for i in sites}
  sign=dict(zip(sites,vals))
  for h2 in [2*(1<<((c*c).bit_length()-1)),2*c*c-1]:
   step=1 if h2%2 else 2
   stop=sqrt(3)*n-h2/2
   v=defaultdict(int)
   S=0;T=P=U=D=V=Uv=Dv=0.
   def move(i,a):
    global S,T,P,U,D,V,Uv,Dv
    if i not in sign:return
    u=a*sign[i];S+=u
    for p in fs[i]:
     b=v[p];v[p]+=u
     x=b*log(p);y=v[p]*log(p)
     T+=y-x;P+=y*y-x*x;U+=y**3-x**3;D+=y**4-x**4
     if 2*p<=h2 and p**5>n**3:V+=y*y-x*x;Uv+=y**3-x**3;Dv+=y**4-x**4
     if not v[p]:del v[p]
   hi=n
   for x in range(n+1,n+h2//2+1):move(x,1)
   hi=n+h2//2
   stats=[0.]*7
   count=0
   for l in range(2*n,int(2*stop)+1,step):
    if l>2*n and (l-step)//2<l//2:move(l//2,-1)
    r=l+h2
    if r//2>hi:hi+=1;move(hi,1)
    if not count:
     exact=defaultdict(int)
     for i in sites:
      if i>hi:break
      for p in fs[i]:exact[p]+=f[i]
     if mode=='actual':audit(l,r,v)
     mismatch=sum(v.get(p,0)!=a for p,a in exact.items())
    if count%4096==0:
     a=[b*log(p) for p,b in v.items()]
     T,P,U,D=(fsum(t**k for t in a) for k in range(1,5))
     vs=[b*log(p) for p,b in v.items() if 2*p<=h2 and p**5>n**3]
     V,Uv,Dv=(fsum(t**k for t in vs) for k in range(2,5))
    Av=6*(V*T*T-V*P-2*Uv*T+2*Dv)
    Q=T**4-6*P*T*T+3*P*P+8*U*T-6*D
    A=6*(P*T*T-P*P-2*U*T+2*D)
    R=Q+A/5
    assert abs(T**4-Q-Av-(6*(P-V)*T*T-3*(P-V)**2+3*V**2+(12*Uv-8*U)*T+6*D-12*Dv))<1e-10*(1+T**4+P**2)
    assert abs(T**4-R-(4.8*P*T*T-1.8*P*P-5.6*U*T+3.6*D))<1e-10*(1+T**4+P**2)
    w=min(step/2,stop-l/2)
    for j,b in enumerate([S**4,T**4,Q,A,R,Av,Q+Av]):stats[j]+=w*b
    count+=1
   scale=n*(h2/2)**2
   stats=[b/scale/(log(n)**4 if j else 1) for j,b in enumerate(stats)]
   out.writerow([n,h2/2,mode,count,mismatch,*[format(z,'.10g') for z in stats],format(abs(stats[4]-stats[2]-stats[3]/5),'.3g')])
