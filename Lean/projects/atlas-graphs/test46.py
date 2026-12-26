from pathlib import Path
from math import gcd,isqrt
import json,hashlib,jepa as j
f=json.load(open('lock46.json'))
def weight(n):
 c=1 if n%5 in (1,4) else -1
 p=2
 while p*p<=n:
  if n%p==0:
   n//=p;c=-c
   if n%p==0:return 0
  p+=1 if p==2 else 2
 return c if n==1 else -c
def side(x,a,b,m):
 return {r:w for r in range(x//a+1,x//b+1) if gcd(r,30*91*209)==1 and (w:=weight(m*r))}
rows=[];bits=[]
for k in range(11):
 x=120013*(2**k)+37
 L=side(x,266,209,91);H=side(x,182,143,209);h=side(13*x//19,182,143,209)
 l=sum(L.values());u=sum(H.values())
 hits=len({19*r for r in L}&{13*r for r in H})
 row=[x,len(L),len(H),l,u,l*u,hits,sum(h.values())]
 rows.append(row);print(row)
 assert L==h
 bits.extend([int(not hits),int(l==sum(h.values())),int(l*u<=0)])
bits.append(int(any(r[5]>0 for r in rows)))
e=Path('data46.json');e.write_text(json.dumps(rows))
print(j.run('reveal',f['trial'],commitment=f['receipt'],target=bits,evidence_source=e.name,evidence_sha256=hashlib.sha256(e.read_bytes()).hexdigest())['receipt'])
print(j.run('audit',f['trial'])['chain_valid'])
