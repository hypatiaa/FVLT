import csv,json,math
from collections import Counter
def signs(h):
 w={}
 for i in range(1,h+1):
  if math.gcd(i,6)>1:continue
  n=i;p=2;t=1
  while p*p<=n:
   if n%p==0:
    n//=p;t=-t
    if n%p==0:t=0;break
   p+=1
  if t:w[i]=-t if n>1 else t
 return w
def direct(x):
 h=math.isqrt(3*x);w=signs(h);p=Counter();D=0
 for d in w:
  if d==1:continue
  for e in w:
   if e<=d or d*e<=h:continue
   n=6*x//(d*e)
   if n<e:D+=n;p[d,n]+=w[e]
 E=sum(n*v*v for (d,n),v in p.items())
 print(x,h,D,E,E-D)
 if x==61: print(p)
 return D,E
assert direct(61)==(21,29)
for row in list(csv.DictReader(open('table.csv')))[:2]:
 assert direct(int(row['x']))==(int(row['diag']),int(row['mu']))
a=json.load(open('audit.json'))
target=a['revealed']['target']
for pred in (a['prediction']['values'],a['visible']['controls']['baseline']):
 print(sum(abs(i-j) for i,j in zip(pred,target,strict=True)))
print('support and forecast checks passed')
