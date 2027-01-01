"""Synthetic coalescence and exact-constant checks. No zeta zeros used."""
import cmath as cm
from math import log,pi
from fractions import Fraction as F

def check(h):
    # D(s) = 1 / [(s-rho)(s-rho-i*h)]. Coalesce exactly at h=0.
    # Removing the common carrier, the residue density is
    # P(z)=(exp(ihz)-1)/(ih).  P'(z)-ihP(z)=1 even at coalescence.
    # z here includes log N. Compare with numerical contour integral.
    w=1j*h
    err=0
    for j in range(21):
        z=30+j/20
        p=z
        term=z
        for k in range(2,80):
            term*=w*z/k
            p+=term
        assert abs(cm.exp(w*z)-w*p-1)<1e-12
        val=0j
        for k in range(1024):
            u=.23*cm.exp(2j*pi*k/1024)
            val+=cm.exp(u*z)/(u-w)/1024
        err=max(err,abs(val-p))
    print(h,err)
    assert err<1e-9

for h in [0,1e-14,1e-8,.01,2*pi/30]:check(h)
# x=log T, delta L=3x/4, log L ~ (5/3)log x.
assert (F(5,2)**5*F(4,3)**3*F(5,3)) == F(5,2)**5/F(3,4)**3*F(5,3)
