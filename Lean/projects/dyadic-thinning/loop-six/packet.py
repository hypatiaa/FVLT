from math import gcd
h=300482
x=(h*h+2)//3
mu=[1]*(h+1)
f=[0]*(h+1)
for p in range(2,h+1):
 if not f[p]:
  for i in range(p,h+1,p):
   f[i]+=1
   mu[i]*= -1 if i%(p*p) else 0
for d in [298483,10007]:
 a={}
 for e in range(d+1,h+1):
  q=6*x//(d*e)
  if q<e and gcd(e,6)==1 and d*e>h:a[q]=a.get(q,0)+mu[d]*mu[e]
 print(d,[(q,z,min(q%72,71-q%72)) for q,z in a.items() if (32 if d==298483 else 16)<abs(z)<=(64 if d==298483 else 32)])
