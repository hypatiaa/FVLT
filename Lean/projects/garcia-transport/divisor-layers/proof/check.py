"""Independent integer interval check. Each edge is rounded outward."""
from math import gcd,isqrt
from fractions import Fraction
def factors(n):
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            yield p
            n//=p
            if n%p==0:
                yield 0
                return
    if n>1: yield n
def w(n):
    z=Fraction(1)
    for p in factors(n): z*=-Fraction(p,p+1)
    return z
D=10**16
def check(n,m):
    lo=hi=0
    z=w(n)
    for a in range(n//2+1,n):
        if gcd(a,6*m)!=1:continue
        e=D*z*w(a)*Fraction(2*a-n,n*a)
        lo+=e.numerator//e.denominator
        hi-=-e.numerator//e.denominator
    print(n,m,lo,hi,'units of 1/',D)
    assert lo<=hi<0
assert list(factors(47041))==[47041]
assert list(factors(47239))==[97,487]
assert 4*97>=256 and 47239-47041<=256
check(47041,1)
check(47239,97)
