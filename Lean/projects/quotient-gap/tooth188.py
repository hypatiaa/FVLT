from math import isqrt,log
from fractions import Fraction as F
from bisect import bisect_right
from itertools import accumulate
def check(N):
    n=N**3
    H=isqrt(3*n*n)
    limit=H//N
    sieve=bytearray([1])*(limit+1)
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((limit-p*p)//p+1)
    primes=[i for i in range(N+1,limit+1) if sieve[i]]
    def response(start):
        cuts=[int(N*start*F(101,100)**j) for j in range(4)]
        D={}
        total=[0,0]
        for i,p in enumerate(primes):
            if p>cuts[3]:break
            if p<=cuts[0]:continue
            w=1 if p<=cuts[1] or p>cuts[2] else -2
            for j in range(max(i+1,bisect_right(primes,n//p)),bisect_right(primes,H//p)):
                x=p*primes[j]
                assert x not in D
                D[x]=w
                total[0]+=w
            for j in range(i+1,bisect_right(primes,isqrt(H//p))):
                v=p*primes[j]
                for k in range(max(j+1,bisect_right(primes,n//v)),bisect_right(primes,H//v)):
                    x=v*primes[k]
                    assert x not in D
                    D[x]=-w
                    total[1]-=w
        return D,total
    a,ta=response(F(1))
    b,tb=response(F(115,100))
    def B(d,e):
        y=sorted(e)
        s=list(accumulate((e[i] for i in y),initial=0))
        return sum(v*(s[-1]+s[bisect_right(y,2*n*n//x)]-s[bisect_right(y,3*n*n//(2*x))]) for x,v in d.items())
    assert a.keys().isdisjoint(b)
    A=sum(a.values());C=sum(b.values())
    row=[B(a,a),B(a,b),B(b,b)]
    q=C*C*row[0]-2*A*C*row[1]+A*A*row[2]
    print(N,ta,tb,row,'balanced numerator',q)
    if N>150:return
    # Whole-endpoint check with integer cumulative shares by sign.
    D=max(abs(A),abs(C))
    if not D:return
    mu=[1]*(H+1)
    flags=bytearray([1])*(H+1)
    for p in range(2,H+1):
        if flags[p]:
            for j in range(2*p,H+1,p):flags[j]=0
            for j in range(p,H+1,p):mu[j]*=-1
            for j in range(p*p,H+1,p*p):mu[j]=0
    left,right={},{}
    acc={1:0,-1:0}
    err=0
    for i in range(n+1,H+1):
        v=mu[i]
        if not v or i%2==0 or i%3==0:continue
        w=C*a.get(i,0)-A*b.get(i,0)
        share=2*D+v*w
        assert 0<=share<=4*D
        new=acc[v]+share
        take=new//(4*D)-acc[v]//(4*D)
        assert take in (0,1)
        acc[v]=new
        (left if take else right)[i]=v
        err+=v*(4*D*take-share)
        assert abs(err)<4*D
    assert left.keys().isdisjoint(right)
    assert abs(sum(left.values())-sum(right.values()))<=1
    print('whole',N,len(left),len(right),B(left,left),B(left,right),B(right,right))
for N in (112,500,1000,2000):check(N)
