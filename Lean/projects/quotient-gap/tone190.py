"""Independent composite Simpson check of the full same-frequency symbol."""
from cmath import exp
from math import log
L=log(3)/2
a=log(1.5)
b=log(2)
def quad(f,l,h,N=131072):
    step=(h-l)/N
    return step/3*(f(l)+f(h)+sum((4 if k%2 else 2)*f(l+k*step) for k in range(1,N)))
for z in [.5+500j,.75+777j,.99+1000j,1+0j]:
    A,R,B=[exp(z*v) for v in [a,L,b]]
    v=((R-1)**2+A+B-2*R+a*z*(B-A))/z**2
    w=quad(lambda u:exp(z*u),0,L)**2+quad(lambda u:u*exp(z*u),a,L)+quad(lambda u:(2*L-u)*exp(z*u),L,b)
    print(z,abs(v-w),abs(v*z*z))
    assert abs(v-w)<1e-12
