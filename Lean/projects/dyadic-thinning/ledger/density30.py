from fractions import Fraction as F
import math
p=[a for a in range(5,35) if math.gcd(a,6)==1 and all(a%i for i in range(2,a))]
s=F(3,2)
for a in p:
 for b in p:
  if a<b<2*a and ((a-b)%9==0 or (a+b)%9==0):
   z=6*(F(1,b)-F(1,min(35,2*a)))*F(a*b,(a+1)*(b+1))
   s+=z;print(a,b,z)
print(s, float(s)*3/math.pi**2,1-float(s)*3/math.pi**2)
