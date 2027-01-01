"""Python 3. Integer widths, all starts. Raw integer sums. No rounding."""
from math import isqrt,gcd
from itertools import permutations
from random import Random
def sectors(p,c,n):
    return [c**4-(6*n-8)*c*c+3*n*(n-2),-4*p*(c**3-(3*n-2)*c),
            6*p*(p-1)*(c*c-n),-4*p*(p-1)*(p-2)*c,p*(p-1)*(p-2)*(p-3)]
def test(X,H):
    U=isqrt(3*X*X)
    assert H**3<=X**2
    mu=[1]*(U+1)
    prime=bytearray([1])*(U+1)
    for p in range(2,U+1):
        if prime[p]:
            for x in range(p,U+1,p):
                mu[x]*=-1
                if x!=p:prime[x]=0
            for x in range(p*p,U+1,p*p):mu[x]=0
    sites=[i for i in range(X+1,U+1) if gcd(i,6)==1 and mu[i]]
    comp=[i for i in sites if not prime[i]]
    signs=[mu[i] for i in comp]
    for mode in ['actual','shuffle']:
        if mode=='shuffle':
            Random(X).shuffle(signs)
            for i,s in zip(comp,signs):mu[i]=s
        w={i:(prime[i],0 if prime[i] else mu[i],1-prime[i]) for i in sites}
        p=c=n=0
        totals=[0]*9
        for y in range(X-H+1,U):
            for i,b in [(y,-1),(y+H,1)]:
                a,d,e=w.get(i,(0,0,0))
                p+=b*a;c+=b*d;n+=b*e
            v=sectors(p,c,n)
            if X<=160:
                raw=[0]*5
                for a,b,d,e in permutations([i for i in range(y+1,y+H+1) if i in w],4):
                    raw[prime[a]+prime[b]+prime[d]+prime[e]]+=mu[a]*mu[b]*mu[d]*mu[e]
                assert raw==v
            q=sum(v)
            assert q==sectors(0,c-p,n+p)[0]
            assert p**4+3*c**4<=6*q-6*v[1]+450*H**2
            assert p**4<=6*sum(v[2:])+324*H**2
            totals=[a+b for a,b in zip(totals,v+[p**4,c**4,q,(c-p)**4])]
        print(X,H,mode,X*H**2,*totals,sep=',')
print('X,H,mode,unit,N0,N1,N2,N3,N4,P4,C4,Q,S4')
for m in [5,10,20,40,60,100]:test(m**3,m**2)
