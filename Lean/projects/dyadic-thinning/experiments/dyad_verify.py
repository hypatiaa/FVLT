heights=[b+i for b in (4131,5255,6010) for i in range(4)]
from knot_phase import weights
from collections import Counter
from math import isqrt
import json
audit=json.load(open("dyad_audit.json"))['audit']
def check(h):
 x=(h*h+2)//3;w=weights(h)
 p=[0]
 for e in range(1,h+1):p.append(p[-1]+w.get(e,0))
 N=Counter();Q=Counter();A=0
 for d in w:
  if d==1:continue
  t=6*x//d
  lo=max(d,h//d,isqrt(t))+1
  hi=h
  c=Counter();v=Counter()
  while hi>=lo:
   n=t//hi
   low=max(lo-1,t//(n+1))
   s=p[hi]-p[low]
   if abs(s)>16:
    j=(abs(s)-1).bit_length()-1
    c[j]+=1
    q=n%72;v[min(q,71-q)]+=s*(1 if q<36 else -1)
   hi=low
  for j,k in c.items():N[j]+=k;Q[j]+=k*k
  A+=sum(t*t for t in v.values())
 P=sum(4**j*k for j,k in Q.items())
 assert A<=4*(3*x).bit_length()*P
 if h in heights:
  i=heights.index(h)
  assert audit['revealed']['target'][i]==4*Q[5]-Q[4]
  assert json.loads(audit['visible']['visible'])['rows'][i]==[h,x,N[4],len(w)]
 return [h,x,N[4],N[5],Q[4],Q[5],4*Q[5]-Q[4],P,A,max(Q,default=0),max((4*Q[j+1]-Q[j] for j in range(4,max(Q,default=4))),default=0)]
if __name__=="__main__":
 print('h,x,N4,N5,Q4,Q5,4Q5-Q4,price,H16,lastLayer,maxInteriorExcess')
 for h in heights+[8192,16384,32768,65536,131072,262144]:
  print(*check(h),sep=',',flush=True)
