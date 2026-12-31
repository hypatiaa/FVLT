"""Check the arithmetic orbit decoder with integer time numerators."""
from fractions import Fraction
from math import gcd,isqrt
def mu(a):
    s=1
    for p in range(2,isqrt(a)+1):
        if a%p==0:
            a//=p
            if a%p==0:return 0
            s=-s
    return -s if a>1 else s
for n in (40,900,2000):
    V=[a for a in range(n+1,isqrt(3*n*n)+1) if gcd(a,6)==1 and mu(a)]
    count=bonus=total=0
    for i,a in enumerate(V):
        total+=1+int(3*n*n<2*a*a<=4*n*n)
        for b in V[i+1:]:
            g=gcd(a,b)
            p,q=(b+a)//(2*g),(b-a)//(2*g)
            assert gcd(p,q)==1 and p>q>0
            D,M=2*(p+q)-2,2*q
            if n==40:
                A={Fraction(k,p) for k in range(2*p)}
                B={Fraction(k,q) for k in range(2*q)}
                assert A&B=={0,1} and len(A|B)==D and len(B)==M
                if (a,b)==(47,55):print(a,b,g,p,q,D,M,2*p*q)
            prod4=g*g*(D+2-2*M)*(D+2)
            assert prod4==4*a*b
            hit=int(6*n*n<prod4<=8*n*n)
            count+=1
            bonus+=hit
            total+=2*mu(a)*mu(b)*(1+hit)
    assert total==sum(mu(a)*mu(b)*(1+int(3*n*n<2*a*b<=4*n*n)) for a in V for b in V)
    print(n,count,bonus,total)
