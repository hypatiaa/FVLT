from math import isqrt
from collections import Counter
from knot_phase import weights
import sys
for H in map(int,sys.argv[1:]):
 x=(H*H+2)//3
 w=weights(H)
 p=[0]
 for i in range(1,H+1):p.append(p[-1]+w.get(i,0))
 Q=Counter();peak=(0,0)
 for d in sorted(w):
  if d==1:continue
  t=6*x//d
  a=max(d,H//d,isqrt(t))
  b=H;c=Counter()
  while b>a:
   n=t//b
   low=max(a,t//(n+1))
   if t//(n*(n+1))<16:break
   y=abs(p[b]-p[low])
   if y>16:c[(y-1).bit_length()-1]+=1
   b=low
  for j in c:Q[j]+=c[j]**2
  if 4*Q[7]-Q[6]>peak[0]:peak=(4*Q[7]-Q[6],d)
 print(H,x,Q,peak,4*Q[7]-Q[6],flush=True)
