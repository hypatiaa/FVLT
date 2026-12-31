"""Exact integer and rational checks. Python 3, no external packages."""
from math import isqrt,gcd
from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations
def sieve(H):
    mu=[1]*(H+1)
    prime=bytearray([1])*(H+1)
    for p in range(2,H+1):
        if prime[p]:
            for i in range(p,H+1,p):
                prime[i]=0
                mu[i]*=-1
            for i in range(p*p,H+1,p*p):
                mu[i]=0
    for i in range(0,H+1,2): mu[i]=0
    for i in range(0,H+1,3): mu[i]=0


    return mu

def ranks(n,V):
    Q=F(16,9)
    parts=[]
    for a in V:
        z=F(a**4,3*n**4)
        i=next(i for i in (-2,-1,0,1) if z<Q**(i+1))
        r=z/Q**i
        assert 1<r<Q
        parts.append((i,r))
    lower=sorted({min(r,Q/r) for i,r in parts if r*r!=Q})
    q=1<<(2*len(V)+2).bit_length()
    ticks={r:j*q//(2*(len(lower)+1)) for j,r in enumerate(lower,1)}
    ticks.update({Q/r:q-v for r,v in list(ticks.items())})
    J=[i*q+(q//2 if r*r==Q else ticks[r]) for i,r in parts]
    assert J==sorted(set(J))
    return q,J



from bisect import bisect_right
from itertools import accumulate

def test(n):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    Q,J=ranks(n,V)
    def prime(a): return all(a%p for p in range(2,isqrt(a)+1))
    L=[a for a in V if 100*a<=105*n and prime(a)]
    H=[a for a in V if 126*n<100*a<=132*n and prime(a)]
    m=min(len(L),len(H))//2*2
    def read(g):
        M=sum(g[a] for a in V)
        A=B=0
        for i,a in enumerate(V):
            for j,b in enumerate(V):
                t=abs(J[i]+J[j])
                x=(a*b)**2
                assert (t<Q)==(3*n*n<2*a*b<4*n*n)
                assert (t>2*Q)==(16*x<27*n**4 or 3*x>16*n**4)
                assert t not in (Q,2*Q)
                A+=g[a]*g[b]*(t<Q)
                B+=g[a]*g[b]*(t>2*Q)
        return M,A,B,F(A-B,2),F(A+B,2)-F(M*M,3),M*M+A
    print(n,len(V),*read(mu))
    values=[]
    for k,orientation in [(0,1),(m,1),(m//2,1),(m//2,-1)]:
        g=mu[:]
        for i,(a,b) in enumerate(zip(L[:m],H[:m])):
            g[a]=orientation if i<k else -orientation
            g[b]=-g[a]
        values.append(read(g))
    assert values[0][0]==values[1][0]==values[2][0]==values[3][0]
    assert values[0][-1]+values[1][-1]-values[2][-1]-values[3][-1]==2*m*m
    print("  m, common M, four W",m,values[0][0],*[t[-1] for t in values])
if __name__=="__main__":
    print("n D M A B odd even_nonconstant W")
    for n in (40,900,2000,5000): test(n)
