"""Integer checks of PrimeLift on half-integral widths. Python 3."""
from math import isqrt,log,fsum
import csv,sys
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['X','twice_H','powers','low_base','high_base','high_power_low_base','high_base_exact_boundary','small_weight','all_weight'])
for t in [25,36,49,100,121,169,289,29,101]:
 for x in [t**3-1,t**3,t**3+1]:
  for h in [2*isqrt(x),2*t**2-(x<t**3),2*t**2-2]:
   assert h**3<=8*x*x
   small=[];allw=[];a=b=c=e=0
   for p in range(5,h//2+1,2):
    if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
    w=log(p)**2/p/log(x)**2
    allw.append(w)
    if p**3<x:small.append(w)
    d=p
    while 2*d<=h:
     if h*h<=4*x:assert h*h<=4*x*d
     if p**3>=x:
      assert h*h<=4*x*d
      b+=1;e+=h*h==4*x*d
     else:
      a+=1;c+=d**3>=x
     if d**6>=x:assert h**5<=32*x**3*d*d
     d*=p
   out.writerow([x,h,a+b,a,b,c,e,'%.10g'%fsum(small),'%.10g'%fsum(allw)])
