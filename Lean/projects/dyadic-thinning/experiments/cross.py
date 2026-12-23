from math import isqrt
from collections import Counter
from csv import DictReader
from knot_phase import weights
for H in [90000,720720]:
 x=(H*H+2)//3
 w=weights(H)
 p=[0]
 for i in range(1,H+1):p.append(p[-1]+w.get(i,0))
 Q=Counter();bad=Counter();history={};mx=Counter()
 for d in sorted(w):
  if d==1:continue
  t=6*x//d
  a=max(d,H//d,isqrt(t))
  b=H;c=Counter()
  while b>a:
   n=t//b
   low=max(a,t//(n+1))
   if b-low<=16 and t//(n*(n+1))<16:break
   y=abs(p[b]-p[low])
   if y>16:c[(y-1).bit_length()-1]+=1
   b=low
  for j in c:Q[j]+=c[j]**2
  for j in range(4,9):
   if 2*c[j+1]>c[j]:bad[j]+=1
   if 4*Q[j+1]>history.get((d//2,j),0) and Q[j+1]:
    import bisect
    if 'keys' not in locals():keys=sorted(w)
    assert 4*Q[j+1]<=history.get((keys[bisect.bisect_right(keys,d//2)-1],j),0)
   history[d,j]=Q[j]
 for r in DictReader(open('results.csv')):
  if int(r['h'])==H:
   j=int(r['j'])
   assert [Q[j],Q[j+1],bad[j]]==[int(r[k]) for k in ['Qj','Qnext','failedRows']]
 print('PASS',H,Q)
 del keys
