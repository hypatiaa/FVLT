"""Exact finite stress test. Only mask zero uses the original Mobius signs."""
from math import isqrt,gcd
from bisect import bisect_right
from itertools import accumulate

def run(n):
    m=isqrt(3*n*n)
    mu=[1]*(m+1)
    seen=bytearray(m+1)
    for p in range(2,m+1):
        if seen[p]:continue
        for i in range(p,m+1,p):
            seen[i]=1
            mu[i]*=-1
        for i in range(p*p,m+1,p*p):mu[i]=0
    V=[i for i in range(n+1,m+1) if mu[i] and gcd(i,6)==1]
    hi=[[] for _ in range(192)]
    lo=[[] for _ in range(192)]
    for i in V:
        if 125*n<100*i<=130*n and mu[i]==1:hi[i%192].append(i)
        if 101*n<100*i<=105*n and mu[i]==-1:lo[i%192].append(i)
    swaps=[set(),set()]
    for a,b in zip(hi,lo):
        t=min(len(a),len(b))//2
        for j in range(2):
            swaps[j].update(a[j*t:(j+1)*t]+b[j*t:(j+1)*t])
    k=len(swaps[0])//2
    assert len(swaps[1])==2*k and swaps[0].isdisjoint(swaps[1])
    W=[]
    for mask in range(4):
        S=[-mu[i] if any(mask&(1<<j) and i in swaps[j] for j in range(2)) else mu[i] for i in V]
        for q in (6,12,24,48,96,192):
            delta=[0]*q
            for i,s in zip(V,S):delta[i%q]+=s-mu[i]
            assert not any(delta)
        F=list(accumulate(S,initial=0))
        W.append(F[-1]**2+sum(s*(F[bisect_right(V,2*n*n//a)]-F[bisect_right(V,3*n*n//(2*a))]) for a,s in zip(V,S)))
    assert W[3]-W[1]-W[2]+W[0]==8*k*k
    print(n,len(V),k,W,8*k*k)
for n in (10000,100000,1000000):run(n)
