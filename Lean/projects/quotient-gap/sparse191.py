"""Synthetic checks only. No claims about actual zeros."""
from cmath import exp,pi
from math import log
from fractions import Fraction as F
def test():
    # At gap zero take the derivative residue. Otherwise take their joint contour.
    rho=.99+17j
    u=log(900)
    radius=.125
    for gap in [0,.01,1e-5,1e-10,1e-14]:
        h=1j*gap
        val=0j
        for k in range(1024):
            z=radius*exp(2j*pi*k/1024)
            val+=exp((rho+z)*u)/(z-h)/1024
        # stable Taylor evaluation of (exp(h*u)-1)/h
        term=u
        total=term
        for j in range(2,32):
            term*=h*u/j
            total+=term
        ref=exp(rho*u)*total
        assert abs(val-ref)<1e-9
        print(gap,abs(val-ref),abs(val))
    # Exact checks on endpoint conventions, including boundary products.
    for n in [40,90,900]:
        from math import isqrt
        V=range(n+1,isqrt(3*n*n)+1)
        for x in V:
            lo=3*n*n//(2*x)
            hi=2*n*n//x
            assert all((lo<y<=hi)==(3*n*n<2*x*y<=4*n*n) for y in V)
    d=F(1,10000)
    c=d/8
    assert 1-d+c+d/8+1+2*c==2-d/2
if __name__=='__main__':test()
