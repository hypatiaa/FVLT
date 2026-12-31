"""Standalone exact checks. Python 3."""
from math import isqrt,gcd
from collections import Counter
from bisect import bisect_right
def sieve(N):
    z=[1]*(N+1)
    prime=bytearray([1])*(N+1)
    for p in range(2,N+1):
        if not prime[p]:continue
        for i in range(p,N+1,p):
            z[i]*=-1
            if i>p:prime[i]=0
        for i in range(p*p,N+1,p*p):z[i]=0
    for i in range(N+1):
        if gcd(i,6)>1:z[i]=0
    return z,prime
limit=2000000
mu,prime=sieve(isqrt(3*(limit+1)**2))
C=[i for i in range(1130,1958) if mu[i]]
assert len(C)==252 and sum(mu[r] for r in C)==0
assert [sum(mu[r] for r in C if r%12==j) for j in (1,5,7,11)]==[-1,7,1,-7]
lo,hi=2*1957**2,6*1130**2
events=Counter()
for r in C:
    for s in C:
        events[3*r*s]+=mu[r]*mu[s]
        events[4*r*s]-=mu[r]*mu[s]
base=sum(v for i,v in events.items() if i<=lo)
steps=sorted((i,v) for i,v in events.items() if lo<i<hi and v)
def direct(t):
    return sum(mu[r]*mu[s] for r in C for s in C if 3*r*s<=t<4*r*s)
def sweep(t):
    return base+sum(v for i,v in steps if i<=t)
assert all(direct(t)==sweep(t) for t in [lo,hi-1]+[x for i,v in steps for x in (i-1,i)])
print(lo,hi,base,steps)
assert len(steps)==17 and {sweep(t) for t in [lo]+[i for i,v in steps]}=={48,50,52,54}

def pack(n):
    P=[p for p in range(n//1130+1,isqrt(3*n*n)//1957+1) if prime[p]]
    assert min(P)>1957
    V=sorted((p*r,-mu[r]) for p in P for r in C)
    A=[a for a,v in V]
    assert len(set(A))==len(A) and all(n<a and a*a<=3*n*n for a in A)
    F=[0]
    for a,v in V:F.append(F[-1]+v)
    W=F[-1]**2+sum(v*(F[bisect_right(A,2*n*n//a)]-F[bisect_right(A,3*n*n//(2*a))]) for a,v in V)
    B=Counter(sweep(6*n*n//(p*q)) for p in P for q in P)
    assert W==sum(i*v for i,v in B.items())
    print(n,len(P),len(V),W,100*len(P),B,flush=True)
pack(1130000000)
pack(3390000000)

def scan():
    S=[0]*12
    count=trials=0
    hi=1
    for a in range(1,limit+1):
        if a>1:
            S[a%12]-=mu[a]
            count-=abs(mu[a])
        for b in range(max(2,isqrt(3*a*a)),isqrt(3*(a+1)**2)+1):
            if b>hi:
                assert b==hi+1
                S[b%12]+=mu[b]
                count+=abs(mu[b])
                hi=b
            if count:
                trials+=1
                if not any(S):return a,b,count,trials
    return None,trials
print('first zero at twelve',scan())
