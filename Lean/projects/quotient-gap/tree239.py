from math import isqrt
from random import Random
rot=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def norm(z):
 a,b=z
 return a*a+a*b+b*b
def plus(x,y):return (x[0]+y[0],x[1]+y[1])
print('X,h,H,D,K,mode,hits,C,rankNumerator,zeroTimesH,maxTimesH,leafSumTimesH,leafZeroTimesH')
for h in (16,32,64,128):
 X=h**3;H=h*h;D=h//8
 end=isqrt(3*X*X);N=end-X;K=(N+H-1)//H
 base=[1]*N+[0]*(K*H-N)
 # restricted Mobius via full sieve
 mu=bytearray(end+1)
 for p in range(2,end+1):
  if mu[p]:continue
  mu[p::p]=bytes([1])*(end//p)
  for n in range((X//p+1)*p,end+1,p):
   base[n-X-1]*=-1
   if p<5 or n%(p*p)==0:base[n-X-1]=0
 perm=base[:];pos=[j for j,x in enumerate(base) if x]
 signs=[base[j] for j in pos];Random(X).shuffle(signs)
 for j,x in zip(pos,signs):perm[j]=x
 alt=[0]*(K*H)
 for j in range(N//(2*D)):
  for i in range(isqrt(D)):
   alt[2*j*D+2*i]=1;alt[(2*j+1)*D+2*i]=-1
 slab=[0]*(K*H)
 for i in range(0,H,2):slab[i]=1 if (i//h)%2==0 else -1
 for mode,w in [('actual',base),('shuffle',perm),('pulses',alt),('slab',slab)]:
  hits=r=0
  for x in w:
   r+=x
   if abs(r)==h:hits+=1;r=0
  tops={};cap=zero=rank=0
  for a in range(6):
   nodes=[]
   for j in range(0,len(w),D):
    u=v=0
    for i in range(j,j+D,2):
     x,y=rot[a*((X+i)//2)%6]
     u+=w[i]*x;v+=w[i]*y
    nodes.append((u,v))
   leaf=sum(map(norm,nodes))*(H//D);cap+=leaf
   L=D;bill=0
   while L<H:
    k=(H//L).bit_length()-2
    new=[];ds=[]
    for i in range(0,len(nodes),2):
     x,y=nodes[i:i+2];z=plus(x,y);new.append(z)
     fee=max(0,norm(x)+norm(y)-norm(z))*(H//L)
     bill+=fee;tops[L,i]=max(tops.get((L,i),0),fee)
     if not a:
      d=(abs(x[0])+abs(y[0])-abs(z[0]))//2
      assert 2*d*d*(H//L)<=fee
      ds.append(d)
    if not a:rank+=2**(k//4)*sum(sorted(ds,reverse=True)[:K])**2
    L*=2;nodes=new
   for i,z in enumerate(nodes):
    bill+=norm(z);tops[H,i]=max(tops.get((H,i),0),norm(z))
   assert bill<=leaf
   if not a:
    zero=bill;leaf0=leaf;C=sum(abs(z[0]) for z in nodes);rank+=C*C
  assert zero<=sum(tops.values())<=cap and rank<=2*K*zero
  if mode=='pulses':assert hits==0 and zero==leaf0
  if mode=='slab':
   assert hits==C==0 and rank==2**(((H//h).bit_length()-2)//4)*(H//4)**2
  print(X,h,H,D,K,mode,hits,C,rank,zero,sum(tops.values()),cap,leaf0,sep=',')
