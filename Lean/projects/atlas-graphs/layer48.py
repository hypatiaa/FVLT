import jepa as j,json,hashlib
from pathlib import Path
v='For n from 1 through 12000000 count cutoffs with sum over prime-count layers of absolute signed imbalances exceeding sqrt(n), and count those at n>=1000000. Use squarefree x coprime to 30*91*209, weight mu(x)chi5(x), include 1.'
t=j.run('mask',discovery=True,definition=v,visible='At 2M and 10M known costs 210 and 513. Range never scanned by this test.',baseline=[0,0])['trial']
j.run('predict',t,reading=v,values=[0,0],method='Both known costs are far below the threshold. Search all intervening cutoffs for spikes.',assumptions='Finite test of a necessary obstruction only.')
h=j.run('fidelity',t,reading=v)
lock=j.run('freeze',t,reading=v,fidelity_receipt=h['receipt'])
Path('lock48.json').write_text(json.dumps(lock))
print(lock['receipt'],flush=True)
from math import isqrt
N=12000000
s=bytearray(N+1)
for p in range(2,N+1):
 if s[p]: continue
 if p in [2,3,5,7,11,13,19]:
  s[p::p]=bytes([128])*(N//p)
  continue
 for k in range(p,N+1,p):s[k]+=1
 if p*p<=N:s[p*p::p*p]=bytes([128])*(N//(p*p))
z=[0]*10;cnt=[0,0];peak=[0,1];big=[0,1];first=[];tot=0
for x in range(1,N+1):
 k=s[x]
 if k>=128:continue
 tot-=abs(z[k]);z[k]+=(-1 if k%2 else 1)*(1 if x%5 in [1,4] else -1);tot+=abs(z[k])
 if tot**2*peak[1]>peak[0]**2*x:peak=[tot,x]
 if x>=1000000 and tot**2*big[1]>big[0]**2*x:big=[tot,x]
 if tot**2>x and len(first)<6:first.append([x,z.copy()])
 if x in (2000000,10000000): print(x,z,tot)
# Count every cutoff, including intervals with no eligible integer.
z=[0]*10;tot=0
for x in range(1,N+1):
 k=s[x]
 if k<128:
  tot-=abs(z[k]);z[k]+=(-1 if k%2 else 1)*(1 if x%5 in [1,4] else -1);tot+=abs(z[k])
 if tot**2>x:
  cnt[0]+=1
  if x>=1000000:cnt[1]+=1
e=Path('layers48.json');e.write_text(json.dumps(dict(count=cnt,first=first,peak=peak,big=big)))
print(e.read_text())
print(j.run('reveal',t,commitment=lock['receipt'],target=cnt,evidence_source=e.name,evidence_sha256=hashlib.sha256(e.read_bytes()).hexdigest())['receipt'])
print(j.run('audit',t)['chain_valid'])
