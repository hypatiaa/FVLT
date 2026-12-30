"""Run python swap_check.py > swap.csv. All sums use integer endpoints."""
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

def test(n,mu):
    V=[d for d in range(n+1,isqrt(3*n*n)+1) if mu[d]]
    J={d:d for d in V}
    lows=[]
    for d in V:
        for k in (4*d-1,4*d+1):
            e,r=divmod(k,3)
            if r==0 and e in J:
                assert J[d]==d and J[e]==e
                J[d],J[e]=e,d
                lows.append(d)
    singles=[d for d in V if d==J[d]]
    def K(d,e): return 1+int(3*n*n<2*d*e<=4*n*n)
    pre=list(accumulate((mu[d] for d in V),initial=0))
    def P(x): return pre[bisect_right(V,x)]
    A={d:pre[-1]+P(2*n*n//d)-P(3*n*n//(2*d)) for d in V}
    def total(f): return sum(f[d]*A[d] for d in V)
    W=total(mu)
    if n<=2000:
        assert W==sum(mu[d]*mu[e]*K(d,e) for d in V for e in V)
    E=[d for d in singles if 150*n<=100*d<=154*n and d%24==5]
    pairs=[]
    for d in singles:
        if not 131*n<=100*d<=132*n: continue
        k=bisect_right(E,2*n*n//d)
        if k<len(E) and (not pairs or E[k]<pairs[-1][1]):
            if pairs: assert K(pairs[-1][0],E[k])==2
            assert K(d,E[k])==1
            pairs.append((d,E[k]))
    for b in (0,len(pairs)//4):
        S={}
        def link(u,v):
            assert u not in S and v not in S
            S[u],S[v]=v,u
        if b:
            for i in range(b):
                link(pairs[i][0],pairs[i][0])
                link(pairs[i+2*b][0],pairs[i+2*b][0])
                link(pairs[i+b][1],pairs[i+3*b][1])
        for group in (lows,[d for d in singles if d not in S]):
            for u,v in zip(group[::2],group[1::2]):
                link(u,v)
                if J[u]!=u: link(J[u],J[v])
        for d in V: S.setdefault(d,d)
        seen=set()
        for d in V:
            assert S[S[d]]==J[J[d]]==d and J[S[d]]==S[J[d]]
            if d not in seen:
                orbit={d,J[d],S[d],S[J[d]]}
                assert seen.isdisjoint(orbit)
                seen.update(orbit)
        assert seen==set(V)
        parts=[]
        for s,t in [(1,1),(1,-1),(-1,1),(-1,-1)]:
            def proj(f,d): return f[d]+s*f[J[d]]+t*f[S[d]]+s*t*f[J[S[d]]]
            q=sum(mu[d]*proj(A,d) for d in V)
            assert 4*q==sum(proj(mu,d)*proj(A,d) for d in V)
            parts.append(q)
        assert sum(parts)==4*W
        if b==0:
            tracks=(lows,[J[d] for d in lows],singles)
            assert sorted(sum(tracks,[]))==V
            odd2=0
            for track in tracks:
                assert sorted(track)==track
                changes=[(mu[u]-mu[v])*(A[u]-A[v])
                         for u,v in zip(track[::2],track[1::2])]
                assert sum(map(abs,changes))<=4*len(V)
                odd2+=sum(changes)
            assert 2*odd2==parts[1]+parts[3]
            assert abs(parts[1])+abs(parts[3])<=24*len(V)
        print(n,len(V),len(lows),len(singles),len(pairs),b,
              sum(S[d]==J[d]==d for d in V),*parts,W,sep=',')
        if len(pairs)<4: break

if __name__=='__main__':
    print('n,D,Jpairs,Jfixed,minor,b,jointFixed,4pp,4pm,4mp,4mm,W')
    ns=[40,640,900,2000,10000,50000,184020,400000]
    mu=sieve(isqrt(3*max(ns)**2))
    for n in ns: test(n,mu)
