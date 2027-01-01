from math import gcd,isqrt
from random import Random
from collections import defaultdict
# z=exp(pi i/3), z^2=z-1
rot=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
units=(1,5,7,11)
chi=((1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1))
def ch(i,n):return chi[i][units.index(n%12)]
for a in range(12):
 for u in units:
  for v in units:
   for k in range(2):
    target=rot[a*((v-u)//2)%6][k]
    total=sum(ch(i,u)*ch(j,v)*ch(i,r)*ch(j,s)*rot[a*((s-r)//2)%6][k]
              for i in range(4) for j in range(4) for r in units for s in units)
    assert total==16*target
print('X,L,P,cells,mode,pairs,families,zero,zeroAbs,maxNorm2,winner,realBasis,zBasis')
for h in (12,20,32):
 X=h**3;end=isqrt(3*X*X)
 w=[1]*(end+1);seen=set()
 for p in range(2,end+1):
  if p in seen:continue
  for n in range(p,end+1,p):
   seen.add(n);w[n]*=-1
   if p<=3 or n%(p*p)==0:w[n]=0
 z=w.copy();pos=[n for n in range(X+1,end+1) if w[n]]
 signs=[w[n] for n in pos];Random(X).shuffle(signs)
 for n,s in zip(pos,signs):z[n]=s
 for L in (h,h*h):
  for P in (max(2,h//2),L):
   for mode,f in [('actual',w),('shuffle',z)]:
    groups=defaultdict(list);pairs=set();occupied=set()
    cells=list(range(X+L,end,2*L))
    for b in cells:
     A=[n for n in range(b-L+1,b+1) if f[n]]
     B=[n for n in range(b+1,min(end,b+L)+1) if f[n]]
     for x in A:
      for y in B:
       m=gcd(x,y);r=x//m;s=y//m;t=s-r
       if t>2*P:continue
       assert gcd(r,s)==1 and t%2==0 and (x,y) not in pairs
       pairs.add((x,y))
       if mode=='actual':assert w[x]*w[y]==w[r]*w[s]
       groups[b,m].append((t,f[x]*f[y]))
     for m in range(1,2*L+1):
      for n in range((b-L)//m+1,min(end,b+L)//m+1):
       assert (m,n) not in occupied
       occupied.add((m,n))
    zero=ab=0;best=(-1,0,0,0)
    for (b,m),rows in groups.items():
     val=sum(v for t,v in rows);zero+=val;ab+=abs(val)
     sums=[[0,0] for a in range(12)]
     for t,v in rows:
      for a in range(12):
       i,j=rot[(a*m*t//2)%6]
       sums[a][0]+=i*v;sums[a][1]+=j*v
     assert sums[0]==[val,0]
     for a,(i,j) in enumerate(sums):
      assert sums[-a%12]==[i+j,-j]
      assert sums[(a+6)%12]==[i,j]
      best=max(best,(i*i+i*j+j*j,-a,i,j))
    n,a,i,j=best
    print(X,L,P,len(cells),mode,len(pairs),len(groups),zero,ab,n,-a,i,j,sep=',')
