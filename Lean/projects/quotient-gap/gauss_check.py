"""Run python gauss_check.py > gauss.csv. All sums use integer endpoints."""
from bisect import bisect_right
from math import isqrt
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
    V=[a for a in range(n+1,H+1) if mu[a]]
    D=len(V)
    q=1<<(2*H).bit_length()
    m=q//4
    # The powers of 5 label the units modulo sign.
    idx={}
    for i in range(m):
        x=pow(5,i,q)
        idx[x]=idx[-x%q]=i
    assert len(idx)==2*m
    W=0
    diag=0
    bins=[0]*m
    for a in V:
        seen=set()
        for b in V:
            k=1+int(3*n*n<2*a*b<=4*n*n)
            val=mu[a]*mu[b]*k
            i=(idx[b]-idx[a])%m
            assert i not in seen and (i==0)==(a==b)
            seen.add(i)
            bins[i]+=val
            W+=val
            if a==b: diag+=val
    assert bins[0]==diag and sum(bins)==W
    assert all(bins[i]==bins[-i] and abs(bins[i])<=2*D for i in range(m))
    # Sum the nonprincipal even characters by their cyclic geometric sums.
    rem=sum((m-1 if i==0 else -1)*v for i,v in enumerate(bins))
    assert W+rem==m*diag
    if n>=48: assert 6*D<=H and rem>=D*D
    echo=sum((-1)**i*v for i,v in enumerate(bins))
    def chi8(a): return 1 if a%8 in (1,7) else -1
    assert echo==sum(chi8(a)*chi8(b)*mu[a]*mu[b]*(1+int(3*n*n<2*a*b<=4*n*n)) for a in V for b in V)
    print(n,H,D,q,m,diag,W,rem,m*diag,echo,max(map(abs,bins)),sum(map(abs,bins)),sep=',')

if __name__=='__main__':
    print('n,H,D,q,even_count,diagonal,W,other_even,total_even,chi8,max_bin,absolute_bins')
    ns=[40,48,100,640,900,2000,4096,10000]
    mu=sieve(isqrt(3*max(ns)**2))
    for n in ns: check(n,mu)
