"""Exact mask cutoffs, floating log shares and NumPy DFT checks."""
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

from math import log
def logbounds(x):
    z=(x-1)/(x+1)
    assert 0<z<1
    s=2*sum(z**(2*j+1)/(2*j+1) for j in range(12))
    return s,s+2*z**25/(25*(1-z*z))

def areas():
    l=F(1732050807568,10**12)
    u=l+F(1,10**12)
    assert l*l<3<u*u
    D=((l-1)**2,(u-1)**2)
    L=tuple(d+(t-1)/2 for d,t in zip(D,logbounds(F(3,2))))
    a,b=3*l/4,3*u/4
    c,e=4/u,4/l
    U=(4-b-e+(a-e)*logbounds(b)[1],4-a-c+(b-c)*logbounds(a)[0])
    for (x,y),i,j in zip([D,L,U],[53589,23862,12721],[53591,23864,12724]):
        assert i<100000*x<=100000*y<j
        print(float(x),float(y))


def form(n,items):
    sites,weights=zip(*items)
    p=list(accumulate(weights,initial=0))
    A=B=0
    for a,w in items:
        A+=w*(p[bisect_right(sites,2*n*n//a)]-p[bisect_right(sites,3*n*n//(2*a))])
        B+=w*(p[bisect_right(sites,isqrt(27*n**4//16)//a)]+p[-1]-p[bisect_right(sites,isqrt(16*n**4//3)//a)])
    return p[-1]**2,A,B

def test(n):
    H=isqrt(3*n*n)
    mu=sieve(H)
    V=[a for a in range(n+1,H+1) if mu[a]]
    factors=defaultdict(list)
    for p in range(5,H+1):
        if mu[p] and not factors[p]:
            for a in range(p,H+1,p):
                if mu[a]:factors[a].append(p)
    rows=defaultdict(list)
    for a in V:
        w=0
        for p in factors[a]:
            d=a//p
            assert mu[a]==-mu[d] and d<=n
            x=log(p)/log(a)
            rows[d].append((a,x))
            w+=x
        assert abs(w-1)<1e-13
    T,A,B=form(n,[(a,mu[a]) for a in V])
    X,Y,Z=form(n,rows[1])
    P=sum(t+a for t,a,b in map(lambda v:form(n,v),rows.values()))
    print(n,len(rows[1]),int(X+Y),int(Y-Z),int(3*(Y+Z)-2*X),round(P,3),round(T+A-P,3),T+A)
    if n<=2000:
        import numpy as np
        Q,J=ranks(n,V)
        N=6*Q
        u=np.zeros(N)
        v=np.zeros(N)
        for a,j in zip(V,J):u[j]=mu[a]
        loc=dict(zip(V,J))
        for d,r in rows.items():
            for a,x in r:v[loc[a]]-=mu[d]*x
        G=np.fft.fft(u)
        assert max(abs(G-np.fft.fft(v)))<1e-9
        k=np.arange(1,N)
        w=np.sin(np.pi*(k%6)/3)/np.tan(np.pi*k/N)/N
        terms=w*(G[1:]**2).real
        assert abs(sum(terms[k%2==1])-(A-B)/2)<1e-7
        assert abs(sum(terms[k%2==0])-((A+B)/2-T/3))<1e-7
if __name__=='__main__':
    areas()
    print("n prime_count rootW root2Odd root6Even P W-P W")
    for n in (40,900,2000,10000,100000):test(n)
