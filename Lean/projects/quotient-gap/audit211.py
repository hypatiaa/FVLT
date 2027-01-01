"""Trial division and sequential edge deletion check for the PrimeDepth peak. Standard library."""
from math import gcd,prod,isqrt
from itertools import combinations
from collections import defaultdict
import csv
from pathlib import Path
def factors(x):
 out=[]
 for a in range(2,isqrt(x)+1):
  if a*a>x:break
  if x%a==0:
   x//=a
   if x%a==0:return []
   out.append(a)
 if x>1:out.append(x)
 return out[::-1]
start=1175313
L=8192
cut=(L+12)//13
fs={x:factors(x) for x in range(start,start+L) if gcd(x,6)==1}
fs={x:v for x,v in fs.items() if v}
def owner(v):
 if v[0]>cut:return v[0]
 d=1
 for p in v:
  d*=p
  if d*8>L:return d
 raise AssertionError
own={x:owner(v) for x,v in fs.items()}
b={x:(-1)**len(v) for x,v in fs.items()}
S=sum(b.values())
g=defaultdict(set)
for x in b:g[own[x]].add(x)
adj={x:set(g[own[x]]) for x in b}
v=[sum(b[x] for x in u) for u in g.values()]
P=sum(x*x for x in v)
Q=S**4-6*P*S*S+3*P*P+8*S*sum(x**3 for x in v)-6*sum(x**4 for x in v)
assert Q==1200793344
extra=[]
for x,y in combinations(fs,2):
 h=gcd(x,y)
 if h>cut and y not in adj[x] and max(factors(h))>cut:extra.append((x,y))
F=sum(b[x]*sum(b[y] for y in adj[x]) for x in b)
for x,y in extra:
 # In the common allowed complement compute the ordered compatible pairs.
 u=adj[x]|adj[y]
 a=sum(b[i] for i in u)
 within=sum(b[i]*b[j] for i in u for j in adj[i]&u)
 incident=sum(b[i]*b[j] for i in u for j in adj[i])
 pairs=(S-a)**2-(F-2*incident+within)
 Q-=12*b[x]*b[y]*pairs
 F+=2*b[x]*b[y]
 adj[x].add(y);adj[y].add(x)
row=next(r for r in csv.DictReader(Path(__file__).with_name("overlap211.csv").open()) if r['mode']=='actual' and int(r['start'])==start)
assert len(extra)==int(row['extra_pairs']) and Q==int(row['Q_free'])
print('extra',len(extra),'Q',Q)
for d in range(2,16):
 signs=[1]*d+[-1]*d
 ans=24*sum(prod(signs[x] for x in v) for v in combinations(range(2*d),4) if d not in v or min(v)>=d)
 assert ans==4*d*(d-1)*(d-2)
print('star examples passed')
