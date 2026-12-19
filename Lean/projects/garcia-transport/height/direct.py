# Independent direct enumeration, no inclusion-exclusion and no float operations.
from math import gcd,isqrt
from fractions import Fraction
def wt(i):
    t=i
    z=Fraction(1)
    for p in range(2,isqrt(i)+1):
        if t%p:continue
        t//=p
        if t%p==0:return Fraction(0)
        z*=Fraction(-p,p+1)
    if t>1:z*=Fraction(-t,t+1)
    return z
A=[]
l=h=0
B=10**24
for r in range(1,10418):
    if gcd(r,6)==1:
        w=wt(r)
        if w:
            for a,n,d in reversed(A):
                if a*2<=r:break
                if gcd(a,r)!=1:continue
                t=(2*a-r)*n*w.numerator*B
                k=2*a*r*d*w.denominator
                l+=t//k;h-=(-t)//k
            A.append((r,w.numerator,w.denominator))
    if r in (8508,8509,8514,8515,9131,10416,10417):print(r,l,h,B)
    if 35<=r<8509:assert l>0

