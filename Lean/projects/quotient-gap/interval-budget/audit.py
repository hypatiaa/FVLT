import csv,math,itertools,cmath,random
from functools import lru_cache
rows=list(csv.DictReader(open('maxima.csv')))
assert len(rows)==2*2*901*12
def mobi(n):
 s=1
 for p in range(2,math.isqrt(n)+1):
  if n%p==0:
   n//=p
   if n%p==0:return 0
   s=-s
 return s if n==1 else -s
mu=list(map(mobi,range(1,16385)))
def audit(row):
 a,b,r,k,U,N=[int(float(row[j])) for j in ['a','b','lane','k','U','N']]
 assert U<=a<b<=min(N,2*a)
 nums=[n for n in range(a+1,b+1) if n%6==r and mu[n-1]]
 assert len(nums)==int(float(row['sites']))
 z=[mu[n-1]/n*cmath.exp(-1j*k*math.log(n)) for n in nums]
 @lru_cache(None)
 def H(q):
  y={}
  for i,v in zip(nums,z):y[i%q]=y.get(i%q,0)+v
  return sum(abs(t)**2 for t in y.values())
 def cost(order):
  q=6;c=0
  for p in order:c+=max(0,H(q)-H(p*q));q*=p
  return c
 costs=[cost(order) for order in itertools.permutations([2,3,5,7])]
 diag=sum(1/n**2 for n in nums)
 for j,v in [('actual',H(6)),('residual',H(1260)),('diag',diag),('fixedCost',costs[0]),('bestCost',min(costs))]:
  assert abs(v-float(row[j]))<1e-8*diag,(j,v,row)
 # Reconstruct centered interpolants independently, using scalar recursion.
 center=math.log(U*N)/2
 cells={}
 for n in nums:
  x=math.log(n)-center
  @lru_cache(None)
  def point(j):
   if j%4==0:return cmath.exp(-1j*j*x),0
   h=1 if j%2 else 2
   s=0;e=560*abs(h*x)**8
   for d,w in enumerate((1225,-245,49,-5)):
    for sign in [-1,1]:
     y,err=point(j+sign*h*(2*d+1))
     s+=w*y;e+=abs(w)*err
   return s/2048,e/2048
  val,e=point(k)
  y,err,w=cells.setdefault(n%1260,([0j]*6,[0.]*6,[0.]*6));i=n//1260%6
  y[i]+=val*mu[n-1]/n;err[i]+=e/n;w[i]+=1/n
 cap=0
 for y,e,w in cells.values():
  def low(coeff):
   return max(0,abs(sum(c*t for c,t in zip(coeff,y)))-sum(abs(c)*t for c,t in zip(coeff,e)))**2
  q2=low([1,-1]*3)
  q=q2
  for j in range(3):
   c=[int(i%3==j)-int(i%3==(j+1)%3) for i in range(6)]
   q+=low(c)+low([(-1)**i*v for i,v in enumerate(c)])
  cap+=min(sum(w)**2-max(0,q2-(sum(w[::2])-sum(w[1::2]))**2),6*sum(min(t,abs(z)+d)**2 for z,d,t in zip(y,e,w))-q)
 assert abs(cap-float(row['cap']))<diag*1e-8
for U in ('1920','7680'):
 for m in sorted({x['metric'] for x in rows}):
  audit(max((x for x in rows if x['metric']==m and x['U']==U),key=lambda x:float(x['maximum'])))
for x in random.Random(1987).sample(rows,100):audit(x)
print('PASS 24 extrema and 100 seeded records. Direct residue sums, all 24 orders and scalar interpolation. Tolerance 1e-8 times diagonal.')
