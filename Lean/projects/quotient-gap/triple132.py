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



def budget(Y,Q):
    triples=[sorted(Y[t+j*2*Q] for j in range(3)) for t in range(2*Q)]
    a,b,c=map(list,zip(*triples))
    A,B,C=map(sum,(a,b,c))
    assert A+B+C>=0 and C>=0
    f,h=(b,c) if B<=0 else ((a,b) if A<=0 else ([min(x,0) for x in a],a))
    r=F(-sum(f),sum(h)-sum(f)) if sum(f) else F(0)
    T=[x+r*(y-x) for x,y in zip(f,h)]
    assert sum(T)==0
    Z=[x-T[i%(2*Q)] for i,x in enumerate(Y)]
    opt=abs(A)+abs(B)+abs(C)
    assert sum(map(abs,Z))==opt and sum(Z)==sum(Y)
    assert all(Z[t]-Z[t+2*Q]==Y[t]-Y[t+2*Q] for t in range(4*Q))
    assert sum(abs(x-y)+abs(z-y) for x,y,z in triples)==C-A
    return C-A,opt

def test(n):
    m=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(m)) if m[a]]
    Q,J=ranks(n,V)
    N=6*Q
    a,b,c=[sum(m[x] for x,t in zip(V,J) if t%3==i) for i in range(3)]
    third=(2*a-b-c)**2-3*(b-c)**2
    if n==900:assert (a,b,c,third)==(-2,-8,-1,-122)
    Y=[0]*N
    M=sum(m[a] for a in V)
    W=M*M
    for i,a in enumerate(V):
        for j,b in enumerate(V):
            t=(J[i]+J[j])%N
            w=m[a]*m[b]
            Y[t]+=w
            W+=w*(3*n*n<2*a*b<=4*n*n)
    assert sum(Y)==M*M and Y[Q]==Y[-Q]==0 and W==M*M+sum(Y[t] for t in range(-Q,Q))
    assert 2*sum(x*(2 if i%3==0 else -1) for i,x in enumerate(Y))==third
    E=[x+Y[-i] for i,x in enumerate(Y)]
    assert 2*(W-M*M)==sum(E[t] for t in range(-Q,Q))
    free,exact=budget(Y,Q)
    _,real=budget(E,Q)
    assert real<=2*exact
    print(n,len(V),N,M,W,sum(map(abs,Y)),free,exact,F(real,2),third)
for n in (40,216,900,2000,5000,10000,20000):test(n)
