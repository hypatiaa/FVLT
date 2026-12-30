"""Exact strip and area, floating secants, and interlacing certificates."""
from pathlib import Path
import sys
from math import isqrt, log, log1p, fsum
from bisect import bisect_right
from itertools import accumulate
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'contact_check.py').exists() else here.parent/'FirstContact'))
from contact_check import sieve,ratio2048

def sweep(V,g,n,w):
    events=[]
    for a,z in zip(V,g):
        x=log(a/(3**.25*n))
        events.extend([(x-w,z,0),(x,-z,0),(-x-w,0,z),(-x,0,-z)])
    events.sort()
    u=v=0
    prev=events[0][0]
    terms=[]
    for x,i,j in events:
        terms.append((x-prev)*((u+v)**2-(u-v)**2))
        prev=x
        u+=i
        v+=j
    assert u==v==0
    return fsum(terms)/4

def interlace(n,V):
    X=[x for x in V if 106*n<100*x<110*n]
    Y=[y for y in reversed(V) if 212*y<300*n<220*y]
    i=prev=count=0
    for y in Y:
        if 2*prev*y>=3*n*n: continue
        while i<len(X) and 2*X[i]*y<=3*n*n: i+=1
        if i==len(X): break
        assert 2*prev*y<3*n*n<2*X[i]*y and X[i]*Y[0]<=2*n*n
        prev=X[i]
        count+=1
    k=count.bit_length()-1
    m=2**k if k>=2 else 0
    return count,m,m*(k-1)//4

def test(n,V,g,label):
    N=n*n
    M=sum(g)
    t=1/(8*n)
    p=list(accumulate(g,initial=0))
    W=M*M
    fringe=[]
    # Slot 2*i precedes site i. Multiple vertical steps commute.
    slots=[0]*(len(V)+1)
    for a,z in zip(V,g):
        i=bisect_right(V,3*N//(2*a))
        j=bisect_right(V,2*N//a)
        slots[i]+=z
        slots[j]-=z
        W+=z*(p[j]-p[i])
        for bidx in (i-1,j):
            if 0<=bidx<len(V):
                P=a*V[bidx]
                gap=log1p((3*N-2*P)/(2*P) if bidx<i else (P-2*N)/(2*N))
                assert gap>1/(8*N)
                if gap<t: fringe.append(z*g[bidx]*(t-gap))
    A=t*W+fsum(fringe)
    assert abs(A-t*W)<=.25
    if n<=10000:
        h=log(4/3)/2
        assert abs(A-(t*M*M+sweep(V,g,n,h+t)-sweep(V,g,n,h)))<1e-7
    row=[(0,M)]
    for z,b in zip(g,slots): row.extend(((0,b),(z,0)))
    row.extend([(0,slots[-1]),(0,-M),(-M,0)])
    costs=[]
    while len(row)>1:
        if len(row)%2: row.append((0,0))
        nxt=[]
        s=0
        for i in range(0,len(row),2):
            x,y=row[i]
            u,v=row[i+1]
            s+=y*u-x*v
            nxt.append((x+u,y+v))
        costs.append(s)
        row=nxt
    assert row==[(0,0)] and sum(costs)==2*W
    print(n,label,len(V),M,W,len(fringe),round(A,9),sum(map(abs,costs)),*interlace(n,V),':'.join(map(str,costs)),sep=',')

print('n,policy,D,M,W,fringe,A,sum_abs_levels,count,m,trace_floor,twice_area_by_level')
for n in (900,10000,100000,200000,500000,1000000):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in V]
    test(n,V,f,'full')
    if n>=100000:
        g=ratio2048(n,V,f)
        test(n,[a for a,z in zip(V,g) if z],[z for z in g if z],'ratio2048')
