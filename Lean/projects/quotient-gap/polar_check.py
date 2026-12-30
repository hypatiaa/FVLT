"""Exact two-polarity ledger. Run python polar_check.py > polar.csv."""
from math import isqrt
from itertools import accumulate

def sieve(h):
    mu=[1]*(h+1)
    primes=bytearray([1])*(h+1)
    for p in range(2,h+1):
        if primes[p]:
            for i in range(p,h+1,p):
                primes[i]=0
                mu[i]*=-1
            for i in range(p*p,h+1,p*p):
                mu[i]=0
    for i in range(h+1):
        if i%2==0 or i%3==0:
            mu[i]=0
    return mu

def check(n):
    x=n*n
    h=isqrt(3*x)
    stack=[]
    used=set()
    pos=neg=0
    k=direct=plus=minus=pairs=paired=cost=strip=0
    r=t=0
    for d in range(n+1,h+1):
        s=mu[d]
        if not s:
            continue
        r+=1
        t+=s
        k+=3*x<2*d*d<=4*x
        lo=max(n,3*x//(2*d))
        hi=min(h,2*x//d)
        direct+=s*(P[h]-P[n]+P[hi]-P[lo])
        b=s*(P[hi]-P[max(d,lo)]) if hi>max(d,lo) else 0
        strip+=b
        a=s*(P[h]-P[d])
        z=a+b
        plus+=(z+1)**2
        minus+=(z-1)**2
        if stack and stack[-1][1]==-s:
            e,_,aa,bb=stack.pop()
            assert e<d and P[d-1]==P[e] and aa+a==-1
            assert d not in used and e not in used
            used.update((d,e))
            pairs+=1
            paired+=bb+b
            cost+=abs(bb+b)
            pos+=max(bb+b,0)
            neg+=max(-bb-b,0)
        else:
            stack.append((d,s,a,b))
    for d,s,a,b in stack:
        assert d not in used and s*t>0
        used.add(d)
    rest=sum(b for _,_,_,b in stack)
    assert len(used)==r==2*pairs+len(stack) and len(stack)==abs(t)
    assert paired+rest==strip and paired==pos-neg and cost==pos+neg
    assert direct==t*t+k+2*(paired+rest)
    assert 2*direct==2*(r+k)+plus-minus
    if n<=512:
        assert direct==sum(mu[d]*mu[e]*(1+(3*x<2*d*e<=4*x))
                           for d in used for e in used)
    print(n,h,r,k,t,pairs,pos,neg,rest,plus,minus,direct,sep=',')

sizes=[*range(1,513),900,16069,167082,1000000]
mu=sieve(isqrt(3*sizes[-1]**2))
P=list(accumulate(mu))
print('n,H,r,k,T,pairs,positive_strip,negative_strip_magnitude,single_strip,Eplus,Eminus,W')
for n in sizes:
    check(n)
