"""Disjoint actual-source witness from signed rows. Python stdlib only."""
from math import gcd,isqrt,prod
import sys,hashlib,collections
X=70_750_000_000
primes=(5,7,11,13)
ds=[prod(p for j,p in enumerate(primes) if b>>j&1) for b in range(16)]
rows={int(l.split()[0][2:]):int(l.split()[1][2:]) for l in open('rows') if l.startswith('d=')}
assert list(rows)==ds
n=250007**2
assert X//2<n<=X and gcd(n,30030)==1
sieve=bytearray([1])*(isqrt(X)+1)
ps=[]
for i in range(2,len(sieve)):
 if sieve[i]:
  ps.append(i)
  for j in range(i*i,len(sieve),i):sieve[j]=0
assert sieve[250007]
def block(lo,hi):
 # segmented factorization of the cofactors in [lo,hi)
 v=list(range(lo,hi));u=[1]*len(v)
 for p in ps:
  if p*p>=hi:break
  for i in range((-lo)%p,len(u),p):
   v[i]//=p
   u[i]=-u[i] if v[i]%p else 0
 for i,x in enumerate(v):
  yield i+lo,(-u[i] if x>1 else u[i])
def face(m):
 return [d for d in ds if X//2<m*d<=X]
T=[]
for t,w in block(31_300_000,31_700_001):
 if w==1 and gcd(t,30030*1561*1591*1601*1615)==1:T.append(t)
print("common square",n,"root",isqrt(n),"available t",len(T))
k=min(len(T),max(rows[7]+rows[35]+rows[1],0),-rows[5])
assert k==5186
# Nodes are actual denominators. Never spend an aggregate twice.
tags={};mates={};history=[];pool={d:[] for d in ds}
def register(q,d,w):
 assert q not in tags and gcd(q,5005)==d and gcd(q,6)==1 and w in (-1,1)
 assert X//2<q<=X and gcd(q//d,30030)==1
 tags[q]=(d,w)
 return q
def link(a,b,why):
 d,s=tags[a];e,t=tags[b]
 assert a not in mates and b not in mates and s+t==0 and a//d!=b//e
 assert d==e or any(d*p==e or e*p==d for p in primes)
 mates[a]=b;mates[b]=a;history.append((why,a,b))
def reopen(a,b):
 assert mates[a]==b and mates[b]==a and tags[a][0]==tags[b][0]
 del mates[a],mates[b]
 history.append(('open',a,b))
paths=[]
for t in T[:k]:
 a,b,c,d=[register(t*h,i,j) for h,i,j in [(1561,7,1),(1591,1,1),(1601,1,-1),(1615,5,-1)]]
 assert all(face(z//tags[z][0])==[tags[z][0]] for z in (a,b,c,d))
 paths.append((a,b,c,d))
 pool[7].append(a);pool[5].append(d);link(b,c,'reserve1')
print("first t",T[0],"last",T[k-1],"first path",paths[0])
# Complete each signed row with concrete surplus terms chosen near the lower end.
# Extra neutral pairs are reserved only for the subsequent longer paths.
neutral={1:[],5:[]}
for d in ds:
 sign=1 if rows[d]>0 else -1
 extra={1:1949,5:1223}.get(d,0)
 wanted={sign:abs(rows[d])-len(pool[d])+extra,-sign:extra}
 selected={1:[],-1:[]}
 low=X//2//d+1
 for m,w in block(low,min(low+600000,X//d+1)):
  if w==0 or gcd(m,30030)!=1:continue
  s=w*(-1)**ds.index(d).bit_count()
  if wanted[s]==0 or m*d in tags:continue
  selected[s].append(register(m*d,d,s))
  wanted[s]-=1
  if wanted[1]+wanted[-1]==0:break
 assert wanted[1]+wanted[-1]==0
 pool[d].extend(selected[sign][extra:])
 for i in range(extra):
  a,b=selected[1][i],selected[-1][i]
  neutral[d].append((a,b));link(a,b,'reserve'+str(d))
 assert len(pool[d])==abs(rows[d])
assert {d:sum(s for i,s in tags.values() if i==d) for d in ds}==rows
def audit(label):
 a=[sum(tags[q][1] for q in pool[d]) for d in ds]
 assert all(abs(s)==len(pool[d]) for s,d in zip(a,ds))
 left=[q for d in ds for q in pool[d]]
 assert len(left)==len(set(left)) and set(left)==set(tags)-set(mates)
 assert all(mates[v]==u for u,v in mates.items())
 assert sum(a)==sum(rows.values()) and len(tags)==len(left)+len(mates)
 print(label,'net',sum(a),'mass',len(left),'live_pairs',len(mates)//2,'rows',a)
def step(p):
 for d in ds:
  if d%p==0:continue
  a,b=pool[d],pool[d*p]
  while a and b and tags[a[-1]][1]!=tags[b[-1]][1]:
   link(a.pop(),b.pop(),'pass'+str(p))
 audit('after '+str(p))
audit('initial')
step(5);step(7)
assert pool[7]==[a for a,_,_,_ in paths] and pool[5][:k]==[d for _,_,_,d in paths]
for a,b,c,d in paths:
 reopen(b,c);link(a,c,'via1');link(b,d,'via1')
del pool[5][:k];pool[7].clear()
audit('diagonal')
step(11);step(13)
# Optional completion via 11--1--5 and 11--1--5--65. Each row has
# distinct units as relays. The rule drains residuals in this fixed order.
for target in [5,65]:
 while pool[11] and pool[target]:
  a=pool[11].pop();b=pool[target].pop()
  pos,neg=neutral[1].pop();reopen(pos,neg)
  link(a,neg,'via1long')
  if target==65:
   pos5,neg5=neutral[5].pop();reopen(pos5,neg5)
   link(pos,neg5,'via5long');pos=pos5
  link(pos,b,'finish')
 audit('to '+str(target))
assert len(pool[65])==6307 and all(tags[q][1]==-1 for q in pool[65])
assert not any(neutral.values())
print('registered',len(tags),'operations',dict(collections.Counter(r[0] for r in history)))
with open('terms.tsv','w') as f:
 for q,(d,w) in sorted(tags.items()):print(q,d,w,mates.get(q,0),sep='\t',file=f)
with open('events.tsv','w') as f:
 for event in history:print(*event,sep='\t',file=f)
print('PASS. The unlisted part of each row has signed sum zero by subtraction.')
