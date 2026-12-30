"""Run python cascade_check.py > cascade.csv. All sums use integer endpoints."""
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
    tracks=[lows,[J[d] for d in lows],[d for d in V if d==J[d]]]
    assert sorted(sum(tracks,[]))==V
    def W(B):
        pre=list(accumulate((mu[d] for d in B),initial=0))
        def P(x): return pre[bisect_right(B,x)]
        return pre[-1]**2+sum(mu[d]*(P(2*n*n//d)-P(3*n*n//(2*d))) for d in B)
    original=W(V)
    for mode in ['last','majority']:
        groups=[[(d,) for d in t] for t in tracks]
        retired={}
        tails=[[] for t in tracks]
        b=1
        w=original
        cost=variation=0
        while any(groups):
            N=sum(map(len,groups))
            E=N*b*b
            cost+=E
            next_groups=[]
            P=Q=R=0
            for i,row in enumerate(groups):
                assert all(len(x)==b and all(mu[d]==mu[x[0]] for d in x) for x in row)
                if len(row)%2:
                    score=sum(mu[x[0]] for x in row)
                    k=len(row)-1 if mode=='last' else next(k for k in range(0,len(row),2) if mu[row[k][0]]*score>0)
                    tail=row.pop(k)
                    tails[i].extend(tail)
                    R+=1
                    for d in tail:
                        assert d not in retired
                        retired[d]=b
                nxt=[]
                for x,y in zip(row[::2],row[1::2]):
                    assert x[-1]<y[0]
                    if mu[x[0]]==mu[y[0]]:
                        nxt.append(x+y)
                        P+=1
                    else:
                        Q+=1
                        for d in x+y:
                            assert d not in retired
                            retired[d]=b
                next_groups.append(nxt)
            live=sorted(d for row in next_groups for x in row for d in x)
            assert len(live)==2*b*P and len(set(live))==len(V)-len(retired)==len(live)
            assert not set(live).intersection(retired)
            z=W(live)
            if n<=2000:
                direct=sum(mu[d]*mu[e]*(1+int(3*n*n<2*d*e<=4*n*n))
                           for d in V for e in V if min(retired.get(d,2*b),retired.get(e,2*b))==b)
                assert direct==w-z
            variation+=abs(w-z)
            assert N==2*(P+Q)+R and abs(w-z)<=24*E
            print(n,mode,len(V),b,N,P,Q,R,E,w,w-z,cost,variation,sum(map(len,tails)),sep=',')
            groups,b,w=next_groups,2*b,z
        assert w==0 and set(retired)==set(V)
        for row,t in zip(tracks,tails):
            u=sum(mu[d] for d in row)
            assert u==sum(mu[d] for d in t)
            if mode=='majority': assert abs(u)==len(t)

if __name__=='__main__':
    print('n,mode,D,b,N,equal,opposite,tails,E,W,delta,cumulative_E,cumulative_abs_delta,tail_sites')
    ns=[40,640,900,2000,10000,50000,184020,400000,1000000]
    mu=sieve(isqrt(3*max(ns)**2))
    for n in ns: test(n,mu)
