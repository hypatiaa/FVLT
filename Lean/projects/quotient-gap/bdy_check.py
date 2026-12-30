"""Run python bdy_check.py > bdy.csv. All sums use integer endpoints."""
from bisect import bisect_right
from math import gcd,isqrt
from itertools import accumulate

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
    V=[d for d in range(n+1,H+1) if mu[d]]
    S=set(V)
    pre=list(accumulate((mu[d] for d in V),initial=0))
    T=pre[-1]
    def P(z): return pre[bisect_right(V,z)]
    def L(d): return 3*n*n//(2*d)
    def R(d): return 2*n*n//d
    def term(d): return mu[d]*(P(R(d))-P(L(d)))
    W=T*T+sum(map(term,V))
    used=set()
    swap={d:d for d in V}
    even=odd=zero=nontrivial=0
    E=A=B=same=exact=count=0
    for a in V:
        for t in (4*a-1,4*a+1):
            b=t//3
            if t%3 or b not in S: continue
            assert a<b and a not in used and b not in used
            assert abs(4*a-3*b)==1 and gcd(a,b)==1
            assert abs(L(a)-R(b))<=1
            used.update((a,b))
            swap[a],swap[b]=b,a
            X,Y=P(R(a))-P(L(a)),P(R(b))-P(L(b))
            u,v=mu[a],mu[b]
            even+=(u+v)*(X+Y)//2
            odd+=(u-v)*(X-Y)//2
            assert (u*X+v*Y==0)==(Y==-u*v*X)
            zero+=int(u*X+v*Y==0)
            nontrivial+=int(u*X+v*Y==0 and X!=0)
            count+=1
            exact+=int(L(a)==R(b))
            x,y=P(L(a)),P(R(b))
            err=mu[a]*(y-x)
            assert abs(err)<=1
            E+=err
            outer=mu[a]*(P(R(a))-P(L(b)))
            diff=(mu[b]-mu[a])*(y-P(L(b)))
            assert term(a)+term(b)==outer+diff+err
            A+=outer
            B+=diff
            same+=int(mu[a]==mu[b])
    assert len(used)==2*count and abs(E)<=count
    C=sum(map(term,S-used))
    assert W==T*T+A+B+C+E
    assert all(swap[swap[d]]==d for d in V)
    assert A+B+E==even+odd
    J=[d for d in V if 131*n<=100*d<=132*n]
    assert used.isdisjoint(J) and n>25
    M=sum(mu[d] for d in J)
    if n<=2000:
        def direct(D):
            return sum(mu[d]*mu[e]*(1+int(3*n*n<2*d*e<=4*n*n)) for d in D for e in D)
        assert W==direct(V) and direct(J)==2*M*M
    print(n,len(V),T*T,count,exact,same,A,B,C,E,W,len(J),M,2*M*M,even,odd,zero,nontrivial,sep=',')

if __name__=='__main__':
    ns=[40,640,899,900,901,1000,2000,10000,50000,100000,184020,200000,1000000]
    mu=sieve(isqrt(3*max(ns)**2))
    print('n,sites,T2,pairs,exact,same,outer,difference,unpaired,shift,W,core_size,core_sum,core_W,even,odd,zero,nontrivial')
    for n in ns: check(n,mu)
