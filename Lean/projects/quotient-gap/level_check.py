"""Run python level_check.py > level.csv."""
from math import isqrt,gcd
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

def check(n,mu):
    H=isqrt(3*n*n)
    seen=set()
    total=perfect=complete=negative=blocks=base=0
    for g in range(max(2,H//37+1),H//35+1):
        if not mu[g]: continue
        blocks+=1
        V=[g*t for t in range(n//g+1,H//g+1) if mu[g*t]]
        A,B,C,D=[int(gcd(g,t)==1) for t in (23,29,31,35)]
        assert V==[g*t for t in (23,29,31,35) if gcd(g,t)==1]
        assert seen.isdisjoint(V)
        seen.update(V)
        L=int(3*n*n<1334*g*g)
        U=int(899*g*g<=2*n*n)
        assert L+U<=1
        z=A*B+2*A*C+B*C-D*(2*A+B+C)
        base+=z
        v=z+L*A*B+U*B*C
        assert -2<=v<=5
        def w(d,e):
            return mu[d]*mu[e]*(1+int(3*n*n<2*d*e<=4*n*n))
        assert all(gcd(d,e)==g for d,e in combinations(V,2))
        assert v==sum(w(d,e) for d,e in combinations(V,2))
        negative+=int(v<0)
        total+=v
        if len(V)==4:
            complete+=1
            x,y,z,t=V
            ok=0 in [w(x,y)+w(z,t),w(x,z)+w(y,t),w(x,t)+w(y,z)]
            assert ok==(L==0)
            perfect+=int(ok)
    if n<=2000:
        sites=[d for d in range(n+1,H+1) if mu[d]]
        assert total==sum(mu[d]*mu[e]*(1+int(3*n*n<2*d*e<=4*n*n))
            for d,e in combinations(sites,2) if (g:=gcd(d,e))>1 and 35*g<=H<37*g)
    if n==640:
        assert total==-1 and all(mu[d] and n<d<=H for d in [667,899,1085])
        assert 37*gcd(667,899)<=H<41*gcd(667,899) and gcd(899,1085)==31
    print(n,blocks,complete,perfect,negative,2*base,2*total,sep=',')

if __name__=='__main__':
    ns=[640,899,900,901,1000,2000,10000,50000,100000,184020,200000,1000000]
    mu=sieve(isqrt(3*max(ns)**2))
    print('n,blocks,complete,perfect_possible,negative,ordered_base,ordered_slice')
    for n in ns: check(n,mu)
