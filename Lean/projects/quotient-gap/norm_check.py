"""Run python norm_check.py > norm.csv. Integer arithmetic only."""
from math import isqrt,gcd
from collections import Counter
from bisect import bisect_right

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

def check(n,mu):
    sites=[d for d in range(n+1,isqrt(3*n*n)+1) if mu[d]]
    E=[e for e in sites if 145*n<100*e<=162*n]
    rows,cols=[],[]
    for d in sites:
        if 125*n<=100*d<=135*n:
            j=bisect_right(E,2*n*n//d)
            if j<len(E) and (not cols or E[j]!=cols[-1]):
                rows.append(d)
                cols.append(E[j])
    r=len(rows)
    assert r and len(set(rows+cols))==2*r
    assert 3*n*n<2*rows[0]*cols[-1]
    assert all(d*e>2*n*n for d,e in zip(rows,cols))
    assert all(d*e<=2*n*n for d,e in zip(rows,cols[1:]))
    assert all(e>f for e,f in zip(cols,cols[1:]))
    K=lambda d,e:1+int(3*n*n<2*d*e<=4*n*n)
    if n<=2000:
        assert all(K(d,e)==1+(i<j) for i,d in enumerate(rows) for j,e in enumerate(cols))
    mods=[2,3,4,5,6,8,25,49,101]
    for q in mods:
        x=[(e*e+3*i+1)%q for i,e in enumerate(cols)]
        v=[mu[e]*a for e,a in zip(cols,x)]
        t=sum(v)
        tail=t
        y=[]
        for d,a in zip(rows,v):
            tail-=a
            y.append(mu[d]*(t+tail)%q)
        if n<=2000:
            assert y==[mu[d]*sum(K(d,e)*a for e,a in zip(cols,v))%q for d in rows]
        u=[mu[d]*b for d,b in zip(rows,y)]
        inv=[2*u[-1]-u[0]]+[a-b for a,b in zip(u,u[1:])]
        assert x==[mu[e]*a%q for e,a in zip(cols,inv)]
    # XOR of squarefree supports has parity omega(d)+omega(e) modulo two.
    parity=[0,0]
    for d in sites:
        parity[int(mu[d]<0)]+=1
    masses=[parity[0]**2+parity[1]**2,2*parity[0]*parity[1]]
    pre=[0]
    for e in sites:
        pre.append(pre[-1]+int(mu[e]<0))
    for d in sites:
        l=bisect_right(sites,3*n*n//(2*d))
        h=bisect_right(sites,2*n*n//d)
        odd=pre[h]-pre[l]
        masses[int(mu[d]<0)]+=h-l-odd
        masses[int(mu[d]>0)]+=odd
    if n<=2000:
        assert masses[0]-masses[1]==sum(mu[d]*mu[e]*K(d,e) for d in sites for e in sites)
    levels={}
    for d in sites:
        assert (-1)**omega[d]==mu[d]
        levels.setdefault(omega[d],[]).append(d)
    grouped=[0,0]
    diagonal=0
    for i,A in levels.items():
        for j,B in levels.items():
            total=len(A)*len(B)+sum(bisect_right(B,2*n*n//d)-bisect_right(B,3*n*n//(2*d)) for d in A)
            grouped[(i+j)%2]+=total
            if i==j:
                diagonal+=total
    assert grouped==masses
    print(n,len(sites),r,len(mods),*masses,masses[0]-masses[1],len(levels),diagonal,sep=',')

def atom(N,expected):
    # Start from the N Fourier lines, with no supplied prime list.
    periods=Counter(N//gcd(k,N) for k in range(N))
    rank,trace={},{}
    edges=0
    for d in sorted(periods):
        below=[a for a in rank if d%a==0]
        covers=[a for a in below if not any(a<b and b%a==0 for b in below)]
        edges+=len(covers)
        rank[d]=max((rank[a]+1 for a in covers),default=0)
        assert all(rank[d]==rank[a]+1 for a in covers)
        trace[d]=int(d==1)-sum(trace[a] for a in below)
        assert sum(periods[a] for a in rank if d%a==0)==d
    assert sorted(rank)==[d for d in range(1,N+1) if N%d==0]
    assert [sum(v==i for v in rank.values()) for i in range(rank[N]+1)]==expected
    return edges,trace

if __name__=='__main__':
    edges,t=atom(900,[1,3,6,7,6,3,1])
    assert edges==54 and t[30]==-1 and t[900]==0 and sum(bool(v) for v in t.values())==8
    edges,t=atom(30030,[1,6,15,20,15,6,1])
    assert edges==192 and all(t.values()) and t[30030]==1
    ns=[900,1000,2000,10000,16069,50000,100000,184020,200000,1000000]
    mu=sieve(isqrt(3*max(ns)**2))
    omega=bytearray(len(mu))
    for p in range(2,len(mu)):
        if not omega[p]:
            for i in range(p,len(mu),p):
                omega[i]+=1
    print('n,D,r,moduli,even_mass,odd_mass,W,levels,same_level_mass')
    for n in ns:
        check(n,mu)
