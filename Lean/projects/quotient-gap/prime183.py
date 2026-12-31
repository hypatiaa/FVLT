from math import log,pi,sqrt,isqrt,cos,sin
from bisect import bisect_right
from itertools import accumulate
from fractions import Fraction
def run(N):
    H=isqrt(12*N*N)
    sieve=bytearray([1])*(H+1)
    for p in range(2,isqrt(H)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((H-p*p)//p+1)
    p=[i for i in range(N+1,H+1) if sieve[i]]
    t=8*pi/log(3)
    def sign(func):
        err=0.
        for a in p:
            err+=func(t*log(a/N))
            y=1 if err>=0 else -1
            err-=y
            yield y
    x,y=[list(sign(f)) for f in (cos,sin)]
    P,Q=[list(accumulate(v,initial=0)) for v in (x,y)]
    def read(n):
        l=bisect_right(p,n)
        h=bisect_right(p,isqrt(3*n*n))
        a,b=(P[h]-P[l])**2,(Q[h]-Q[l])**2
        for i in range(l,h):
            j=bisect_right(p,3*n*n//(2*p[i]),l,h)
            k=bisect_right(p,2*n*n//p[i],l,h)
            a+=x[i]*(P[k]-P[j])
            b+=y[i]*(Q[k]-Q[j])
        return a,b
    rows=[read(N+i*N//32) for i in range(33)]
    print(N,len(p),*map(sum,zip(*rows)),max(map(sum,rows)))
for N in (10000,100000,1000000):run(N)
