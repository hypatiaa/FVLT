import jepa as j,json,hashlib,itertools,math
from pathlib import Path
F=json.load(open('lock45.json'))
N=82000000//91+1
mu=[1]*(N+1);sieve=bytearray(N+1)
for p in range(2,N+1):
 if sieve[p]:continue
 for i in range(p,N+1,p):mu[i]*=-1;sieve[i]=1
 for i in range(p*p,N+1,p*p):mu[i]=0
def s(r):return mu[r]*(1 if r%5 in (1,4) else -1)
def cubes(M,k):
 pairs=[(41,43),(71,73),(101,103)][:k]
 prod=math.prod(p for p,q in pairs)
 hits=[]
 for n in sorted(M):
  if n%prod:continue
  V=[(n//prod)*math.prod(t) for t in itertools.product(*pairs)]
  if all(v in M for v in V):
   assert sum(M[v] for v in V)==0
   hits.append(V)
 return hits
rows=[];bits=[]
for X in [10000*2**k for k in range(14)]+[70000000]:
 M={};visible=0
 for r in range(1,X//91+1):
  if not mu[r] or math.gcd(r,30*91*209)!=1:continue
  V=[r*p for p in (91,133,143,209)]
  missing=[i for i,v in enumerate(V) if not X//2<v<=X]
  t=91 if X//266<r<=X//209 else 209 if X//182<r<=X//143 else 0
  assert (len(missing)==1)==bool(t)
  if not t:continue
  n=V[missing[0]]
  assert n==r*t and (X//4<n<=X//2 or X<n<=2*X)
  M[n]=s(r)
  visible+=sum(s(r)*a for i,a in enumerate([1,-1,-1,1]) if i not in missing)
 T=sum(M.values());assert T==-visible
 sq=cubes(M,2);cu=cubes(M,3)
 row=[X,len(M),T,len(sq),len(cu)]
 print(row,cu[:1]);rows.append([row,sq[:1],cu[:1]])
 if X not in (10000,70000000):bits.extend([int(T!=0),int(T*T<=len(M)),int(bool(sq)),int(bool(cu))])
e=Path('boundary45.json');e.write_text(json.dumps(rows))
print('hits',sum(i==b for i,b in zip(bits,F['prediction']['values'])),len(bits))
print(j.run('reveal',F['trial'],commitment=F['receipt'],target=bits,evidence_source=e.name,evidence_sha256=hashlib.sha256(e.read_bytes()).hexdigest())['receipt'])
print(j.run('audit',F['trial'])['chain_valid'])
