# Independent enumeration by ascending prime products. No least-factor or Mobius table.
from math import isqrt
from collections import Counter
import json
def run(N):
 v=bytearray([1])*(N+1)
 for i in range(2,isqrt(N)+1):
  if v[i]:v[i*i::i]=bytes((N-i*i)//i+1)
 ps=[i for i in range(17,N+1,2) if v[i] and i!=19]
 def ch(p):return 1 if p%5 in (1,4) else -1
 leftover=[];mate={};rank={}
 for p in reversed(ps):
  if leftover and ch(p)!=ch(leftover[-1]):
   q=leftover.pop();mate[p]=q;mate[q]=p
   rank[p]=rank[q]=len(mate)//2
  else:leftover.append(p)
 assert len(leftover)==abs(sum(map(ch,ps)))
 def generate(n,start,sign,factors):
  yield n,sign,factors
  for i in range(start,len(ps)):
   p=ps[i];z=p*n
   if z>N:break
   yield from generate(z,i+1,-sign*ch(p),factors+(p,))
 def swap(n,f):
  p=min((p for p in f if p in mate and mate[p] not in f),key=rank.get,default=None)
  if p is None:return n,f
  return (n//p)*mate[p],tuple(sorted(mate[p] if x==p else x for x in f))
 sums=Counter();counts=Counter();bylayer=Counter();signed=Counter()
 for n,z,f in generate(1,0,1,()):
  t,g=swap(n,f)
  if t==n:kind='unhit'
  else:
   assert swap(t,g)==(n,f)
   val=1
   for p in g:val*=-ch(p)
   assert val==-z
   kind='matched' if t<=N else 'leak'
  counts[kind]+=1;sums[kind]+=z
  bylayer[kind,len(f)]+=1;signed[kind,len(f)]+=z
 assert sums['matched']==0 and bylayer['unhit',1]==len(leftover)
 assert not bylayer['leak',1]
 print(N,len(ps),len(mate)//2,'prime imbalance',sum(map(ch,ps)),'total',sum(counts.values()),sum(sums.values()))
 for kind in ['unhit','leak','matched']:
  print(kind,counts[kind],sums[kind],[(k,bylayer[kind,k],signed[kind,k]) for k in range(10) if bylayer[kind,k]])
 return {'N':N,'primes':len(ps),'pairs':len(mate)//2,'counts':dict(counts),'sums':dict(sums),'layers':[[a,b,c,signed[a,b]] for (a,b),c in sorted(bylayer.items()) if c]}
with open('audit47.json','w') as file:json.dump([run(n) for n in [2000000,10000000]],file,indent=2)
