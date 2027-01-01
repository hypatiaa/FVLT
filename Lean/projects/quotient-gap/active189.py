"""Exact active-prime experiment. Run from this folder with Python 3."""
from bisect import bisect_right
from collections import defaultdict,Counter
from csv import writer
from itertools import product
from math import isqrt,prod,factorial,gcd
from pathlib import Path

def J(x):
    return {1:0,8:0,2:1,7:1,4:2,5:2}[x%9]

def twists(m,poly):
    def mul(a,b):
        v=0
        while b:
            if b&1:v^=a
            a<<=1
            if a>>m:a^=poly
            b>>=1
        return v
    def sq(a):return mul(a,a)
    def F(T):return None if T is None else tuple(map(sq,T))
    def plus(T):
        if T is None:return 0,0
        x,y=T
        if not x:return None if y else (0,1)
        l=next(a for a in range(1<<m) if mul(a,x)==y)
        z=sq(l)^x
        return z,mul(l,z)^1
    pts=[None]+[(x,y) for x,y in product(range(1<<m),repeat=2) if sq(y)^y==mul(sq(x),x)]
    assert all(plus(t) in pts and plus(plus(plus(t)))==t for t in pts)
    return [[t for t in pts if F(t)==op(t)] for op in (lambda t:t,plus,lambda t:plus(plus(t)))]

def reference():
    assert all(J(a*b)==(J(a)+J(b))%3 for a,b in product((1,2,4,5,7,8),repeat=2))
    for m,poly in [(1,3),(2,7),(3,11)]:
        w=twists(m,poly)
        assert list(map(len,w))==([3,3,3] if m==3 else [3,0,0])
        print('F',2**m,w)
    assert (3,7) in w[1]
    V=list(product(range(5),range(3),range(2)))
    for primes in [(2,3,5),(17,7,5)]:
        stats=Counter()
        for u,v in product(V,repeat=2):
            if sum(u)!=sum(v):continue
            delta=(v[1]-v[2]-u[1]+u[2])%3
            gap=[abs(x-y) for x,y in zip(u,v)]
            stats[delta,'pairs']+=1
            stats[delta,'paths']+=factorial(sum(gap))//prod(map(factorial,gap))
            if primes[0]==17:
                for e in (u,v):
                    assert J(prod(p**k for p,k in zip(primes,e)))==(e[1]-e[2])%3
        assert [stats[i,'pairs'] for i in range(3)]==[50,46,46]
        assert stats[0,'paths']==270 and sum(stats[i,'paths'] for i in range(3))==734
        print(primes,stats)

def run(n,rows):
    H=isqrt(3*n*n)
    rank=bytearray(H+1)
    good=bytearray([1])*(H+1)
    for p in range(2,H+1):
        if rank[p]:continue
        for i in range(p,H+1,p):rank[i]+=1
        for i in range(p*p,H+1,p*p):good[i]=0
    cells=defaultdict(list)
    for i in range(n+1,H+1):
        if good[i] and gcd(i,6)==1:cells[rank[i],J(i)].append(i)
    table=Counter()
    for (k,j),xs in cells.items():
        for x in xs:
            l=3*n*n//(2*x)
            h=2*n*n//x
            for (b,u),ys in cells.items():
                table[b-k,(u-j)%3]+=len(ys)+bisect_right(ys,h)-bisect_right(ys,l)
    V=sorted(x for xs in cells.values() for x in xs)
    prefix=[0]
    for x in V:prefix.append(prefix[-1]+(-1)**rank[x])
    raw=sum((-1)**rank[x]*(prefix[-1]+prefix[bisect_right(V,2*n*n//x)]-prefix[bisect_right(V,3*n*n//(2*x))]) for x in V)
    assert all(table[k,j]==table[-k,(-j)%3] for k,j in table)
    assert raw==sum((1 if k%2==0 else -1)*v for (k,j),v in table.items())
    for (k,j),v in sorted(table.items()):rows.writerow([n,k,j,v,v if k%2==0 else -v])
    closed=[table[0,j] for j in range(3)]
    print(n,len(V),len(cells),closed,sum(closed),raw-sum(closed),raw)
    if n==900:
        for key,vs in sorted(cells.items()):print(key,len(vs),vs[:4])

if __name__=='__main__':
    reference()
    with Path(__file__).with_name('ActiveTwist.csv').open('w',newline='') as out:
        rows=writer(out,lineterminator='\n')
        rows.writerow(['n','rank_difference','twist_mod_3','weighted_count','signed_total'])
        for n in [40,900,2000,5000,65536,262144,1048576]:run(n,rows)
