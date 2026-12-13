"""Construct actual disjoint unit pairs at X=720720, with no target balance."""
from math import gcd,prod,isqrt
from hashlib import sha256
from collections import Counter
X=720720
mu=[1]*(X+1)
prime=bytearray([1])*(X+1)
for p in range(2,X+1):
 if not prime[p]:continue
 for n in range(p,X+1,p):
  if n!=p:prime[n]=0
  mu[n]=-mu[n]
 for n in range(p*p,X+1,p*p):mu[n]=0
assert prime[60013] and prime[601] and mu[601**2]==0 and X//2<601**2<=X
D=[prod(p for j,p in enumerate((5,7,11,13)) if i>>j&1) for i in range(16)]
stack=[[] for _ in D]
seen=set()
cnt=Counter()
digest=sha256()
def pair(a,b,stage):
 assert a not in seen and b not in seen and a!=b and mu[a]*mu[b]==-1
 u,v=gcd(a,5005),gcd(b,5005)
 assert u==v if stage==1 else u*stage==v
 assert a//u!=b//v
 assert X//2<min(a,b)<=max(a,b)<=X
 assert gcd(a*b,6)==1
 seen.update((a,b));cnt[stage]+=1
 digest.update(f'{stage},{a},{b}\n'.encode())
 if a//u==60013 or b//v==60013:
  print('source pair',stage,[(z,z//w,w,mu[z]) for z,w in ((a,u),(b,v))])
for i,d in enumerate(D):
 s=stack[i]
 for m in range((X//2)//d+1,X//d+1):
  if gcd(m,30030)!=1 or not mu[m]:continue
  n=m*d
  if s and mu[s[-1]]==-mu[n]:pair(s.pop(),n,1)
  else:s.append(n)
print('rows', [sum(mu[n] for n in s) for s in stack])
for j,p in enumerate((5,7,11,13)):
 for i,d in enumerate(D):
  if i>>j&1:continue
  a,b=stack[i],stack[i+(1<<j)]
  while a and b and mu[a[-1]]!=mu[b[-1]]:pair(a.pop(),b.pop(),p)
 print('stage',p,'pairs',cnt[p],'remaining',sum(map(len,stack)))
left=[n for s in stack for n in s]
assert len(set(left))==len(left) and set(left).isdisjoint(seen)
assert set(left)|seen=={n for n in range(X//2+1,X+1) if mu[n] and gcd(n,6)==1}
print('in-row pairs',cnt[1],'all pairs',sum(cnt.values()),'pairs sha256',digest.hexdigest())
print('survivors',[(d,len(s),sum(mu[n] for n in s)) for d,s in zip(D,stack) if s])
print('remaining denominators',left)
