from fractions import Fraction as F
from math import gcd, isqrt
from functools import lru_cache
@lru_cache(None)
def w(a):
    if gcd(a,6)!=1:return 0
    z=F(1)
    for p in range(5,isqrt(a)+1,2):
        if a%p==0:
            a//=p
            if a%p==0:return 0
            z*=-F(p,p+1)
    return z if a==1 else -z*F(a,a+1)
def test(p,q):
    n=p*q
    E={a:w(n)*w(a)*F(2*a-n,n*a) for a in range(n//2+1,n) if w(a)}
    vals=[sum((v for a,v in E.items() if gcd(a,m)==1),F()) for m in (1,p,q,n)]
    u,v,z,t=vals
    assert v+z==u+t and abs(v-t)<=F(1,q) and abs(u-t)<=F(1,p)+F(1,q)
    small=sum((w(p)*w(i)*F(2*i-p,p*i) for i in range(p//2+1,p) if gcd(i,p)==1),F())
    assert v-t==small*F(q,(q+1)**2)
    if n==64463:
        assert v-t==E[5*q] and [a for a in E if a%q==0]==[5*q]
        assert F(-80440793-595245518,10**12)<=t<=F(-80279876-595084601,10**12)
    print(p,q,' '.join(f'{float(x):.12g}' for x in vals), 'exact large-wire error zero',v==t)
print('p q W1 Wp Wq Wpq')
for p,q in [(5,7),(11,13),(19,23),(97,101),(7,9209)]:test(p,q)


