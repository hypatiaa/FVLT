from fractions import Fraction as F
from math import gcd,isqrt
from test_wire import w
def delta(p):
    return sum((w(p)*w(i)*F(2*i-p,p*i) for i in range(p//2+1,p) if gcd(i,p)==1),F())
for q in [5,7,11,19,31,53,97,127]:
    lifted=F();small=F();mass=F()
    for p in range(1,q):
        n=p*q
        v=sum((w(n)*w(a)*F(2*a-n,n*a) for a in range(n//2+1,n) if gcd(a,p)==1 and gcd(a,n)>1),F())
        lifted+=v;mass+=abs(v);small+=delta(p)
        assert lifted==small*F(q,(q+1)**2)
    print('q',q,'prefixes',q-1,'net',float(lifted),'absolute',float(mass),'PASS')
