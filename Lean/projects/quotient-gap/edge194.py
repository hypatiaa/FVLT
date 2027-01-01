"""No floating point in the arithmetic test. The argument s is the scale squared."""
from math import isqrt
from fractions import Fraction as F
from itertools import accumulate
from random import Random
def mobius(n):
    f=[1]*(n+1)
    f[0]=0
    seen=bytearray(n+1)
    for p in range(2,n+1):
        if seen[p]:continue
        for i in range(p,n+1,p):
            seen[i]=1
            f[i]*=-1
        for i in range(p*p,n+1,p*p):f[i]=0
    for i in range(0,n+1,2):f[i]=0
    for i in range(0,n+1,3):f[i]=0
    return f
def root(s):return isqrt(int(s))
def check(f,S,s):
    a,b,c=root(s),root(3*s),root(4*s/3)
    assert b<len(f)
    m,p=S[b]-S[a],S[b]-S[c]
    def A(t):
        l=root(t)
        top=int(3*t/2)
        return sum(f[x]*(S[top//x]-S[l]) for x in range(l+1,root(9*t/4)+1))
    low,high=int(3*s/2),int(2*s)
    w=m*m+sum(f[x]*(S[min(b,high//x)]-S[max(a,low//x)]) for x in range(a+1,b+1))
    if b<=105:
        assert w==sum(f[x]*f[y]*(1+(3*s<2*x*y<=4*s)) for x in range(a+1,b+1) for y in range(a+1,b+1))
    A0,A1=A(s),A(4*s/3)
    assert w==2*m*m-p*p+A1-A0
    return m,p,A0,A1,w
if __name__=='__main__':
    rng=Random(194)
    for f in [[0]+[1]*4096,[0]+[rng.randrange(-4,5) for _ in range(4096)],mobius(4096)]:
        S=list(accumulate(f))
        for n in range(1,201):
            first=last=None
            t=F(n*n)
            diff=0
            for k in range(10):
                m,p,A0,A1,w=check(f,S,t)
                if first is None:first=A0
                else:assert last==A0
                last=A1
                diff+=w-2*m*m+p*p
                t*=F(4,3)
            assert diff==last-first
    f=mobius(1820000)
    S=list(accumulate(f))
    for n in [40,900,2000,5000,65536,262144,1048576]:
        print(n,*check(f,S,F(n*n)))
