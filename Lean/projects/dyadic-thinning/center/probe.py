from collections import defaultdict, Counter
from math import isqrt
P=defaultdict(list)
for l in open('regen/ticks'):
 d,q,z=map(int,l.split());P[d].append((q,z))
a={d:[s,b,w] for d,s,b,w in (map(int,l.split()) for l in open('300482.dat'))}
def stats():
 cnt=Counter()
 with open('edges.tsv','w') as out:
  print('bill donor units heavy matched opposed aligned',file=out)
  for l in open('cross'):
   d,j,n=map(int,l.split());assert d%6==1 and j%6==5
   H=[(q,z) for q,z in P[d] if abs(z)>32]
   L=[(r,y) for r,y in P[j] if abs(y)<=32]
   M=[(q,z) for q,z in H if any((q+r+1)%72==0 for r,y in L)]
   O=[(q,z) for q,z in H if any((q+r+1)%72==0 and z*y>0 for r,y in L)]
   C=[(q,z) for q,z in O if (d+2*q+1)%6==0]
   print(d,j,n,len(H),len(M),len(O),len(C),file=out)
   cnt['edges']+=1;cnt['units']+=n
   for k,v in zip(['reflection','opposed','aligned'],[M,O,C]):
    if v:cnt[k+'Any']+=1
    if len(v)==len(H):cnt[k+'All']+=1;cnt[k+'RowsUnits']+=n
 print(cnt)
def assign(mode):
 donors=defaultdict(list)
 for j,(s,b,w) in a.items():
  if j%6!=5 or w!=1 or s<9:continue
  K=Counter((r%72,y>0 if mode else True) for r,y in P[j] if abs(y)<=32 and (j+2*r+1)%6==0)
  for key,m in K.items(): donors[key].append([j,m*m])
 left=2731
 for v in donors.values():v.reverse()
 with open('newcross','w') as out:
  for d,(s,b,w) in reversed(a.items()):
   if d%6!=1 or w!=1 or not b:continue
   H=Counter((q%72,z>0 if mode else True,(abs(z)-1).bit_length()-1) for q,z in P[d] if abs(z)>32 and (d+2*q+1)%6==0)
   for (q,sign,k),m in H.items():
    t=m*m*4**(k-4)
    for row in donors[71-q,sign]:
     j,v=row
     if 3*j>2*d+2 or not v:continue
     n=min(v,t,left)
     if not n:break
     print(d,j,n,q,int(sign),k,file=out)
     row[1]-=n;left-=n;t-=n;a[d][1]-=n;a[j][0]-=n
   if not left:break
 print('short',left)
 with open('rem','w') as out:
  for d,(s,b,w) in a.items():print(d,s if isqrt(s)**2!=s or s>=9 or d in touched else 0,b,w,file=out)
import sys
touched={d for d,(s,b,w) in a.items() if s>=9}
if len(sys.argv)==1:stats()
else:assign(int(sys.argv[1]))
