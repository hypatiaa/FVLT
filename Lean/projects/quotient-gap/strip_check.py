"""Exact strip and controlled signs. Run python strip_check.py > strip.csv."""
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

def score(n,sites,v):
    h=isqrt(3*n*n)
    prefix=list(accumulate(v.get(i,0) for i in range(h+1)))
    return prefix[h]**2+sum(v[d]*(prefix[min(h,2*n*n//d)]-
        prefix[max(n,3*n*n//(2*d))]) for d in sites)

def products(n,sites,mu,total):
    groups={}
    for i,d in enumerate(sites):
        for e in sites[i:]:
            k=d*e
            if 2*k>4*n*n:
                break
            if 3*n*n<2*k:
                groups.setdefault(k,[]).append((d,e))
    val=sum(mu[d] for d in sites)**2
    for k,pairs in groups.items():
        signs={mu[d]*mu[e] for d,e in pairs}
        assert len(signs)==1
        assert len({i for pair in pairs for i in pair})==sum(1+(d!=e) for d,e in pairs)
        val+=signs.pop()*sum(1+(d!=e) for d,e in pairs)
    assert val==total
    if n==1000:
        assert groups[1616615]==[(1001,1615),(1045,1547),(1105,1463),(1235,1309)]
        assert all(mu[d]*mu[e]==1 for d,e in groups[1616615])

def check(n,mu):
    t=n//20
    sites=[d for d in range(n+1,isqrt(3*n*n)+1) if mu[d]]
    real={d:mu[d] for d in sites}
    w=score(n,sites,real)
    if n==184020:
        p=[d for d in sites if real[d]==1]
        q=[d for d in sites if real[d]==-1]
        assert len(p)==len(q) and {i for pair in zip(p,q) for i in pair}==set(sites)
    if n<=2000:
        products(n,sites,mu,w)
    boxes=[[d for d in sites if i*t<d<=(i+1)*t] for i in (21,25,33)]
    a=min(map(len,boxes))//4
    selected=[b[:4*a] for b in boxes]
    inside=set().union(*selected)
    assert len(inside)==12*a
    out={d:(-1)**i for i,d in enumerate(d for d in sites if d not in inside)}
    values=[]
    for counts,factor in [((3,0,3),24),((4,2,0),-32)]:
        v=out.copy()
        for b,c in zip(selected,counts):
            v.update({d:1 if i<c*a else -1 for i,d in enumerate(b)})
        assert v.keys()==real.keys() and sum(v.values())==len(sites)%2
        pos=[d for d in sites if v[d]==1]
        neg=[d for d in sites if v[d]==-1]
        pairs=list(zip(pos,neg))
        assert len(set(i for p in pairs for i in p))==2*len(pairs)==len(sites)-len(sites)%2
        y=score(n,sites,v)
        assert abs(y-factor*a*a)<=2*n
        values.append(y)
    print(n,len(sites),sum(real.values()),w,a,len(sites)%2,*values,sep=',')

print('n,sites,mu_mass,W_mu,a,control_mass,W_positive_control,W_negative_control')
mu=sieve(isqrt(3*200000**2))
for n in [*range(20,2001,20),5000,10000,20000,50000,100000,184020,200000]:
    check(n,mu)
