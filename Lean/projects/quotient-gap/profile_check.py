"""Full square-cutoff profile matrices and counterfactual sign placements.
Run with Python and NumPy. No oracle or precomputed Möbius values.
"""
from math import isqrt
import numpy as np

def sieve(limit):
    prime=np.ones(limit+1,bool)
    good=np.ones(limit+1,bool)
    count=np.zeros(limit+1,np.int8)
    for p in range(2,limit+1):
        if prime[p]:
            prime[p*2::p]=False
            count[p::p]+=1
            good[p*p::p*p]=False
    good[::2]=False
    good[::3]=False
    count[~good]=0
    return count

def check(n,counts):
    x=n*n
    d=np.flatnonzero(counts[n+1:isqrt(3*x)+1])+n+1
    k=counts[d]
    lo=np.searchsorted(d,3*x//(2*d),side='right')
    hi=np.searchsorted(d,2*x//d,side='right')
    def apply(v):
        s=np.r_[0,v.cumsum(dtype=np.int64)]
        return s[-1]+s[hi]-s[lo]
    def mu(t):return 1-2*(t.astype(np.int64)%2)
    v=mu(k)
    rows=v*apply(v)
    W=int(rows.sum())
    # Disjoint true pairs. The 95 side is divisible by 5, the 101 side never is.
    mult=np.arange(n//95+1,isqrt(3*x)//101+1)
    mult=mult[(counts[mult]>0)&(np.gcd(mult,95*101)==1)]
    ia=np.searchsorted(d,95*mult)
    ib=np.searchsorted(d,101*mult)
    assert np.array_equal(d[ia],95*mult) and np.array_equal(d[ib],101*mult)
    assert np.all(v[ia]==-v[ib]) and np.unique(np.r_[ia,ib]).size==2*len(mult)
    paired=int((rows[ia]+rows[ib]).sum())
    rest=rows.copy()
    rest[ia]=rest[ib]=0
    assert paired+int(rest.sum())==W
    groups=np.unique(k)
    matrix=np.array([[int((v*(k==i))@apply(v*(k==j))) for j in groups] for i in groups],dtype=np.int64)
    assert (matrix==matrix.T).all() and matrix.sum()==W
    assert np.all(matrix.diagonal()>0)
    if n<=1000:
        K=1+((3*x<2*d[:,None]*d)&(2*d[:,None]*d<=4*x))
        assert W==int(v@K@v)
    block=[np.flatnonzero((a*n<100*d)&(100*d<=b*n)) for a,b in [(104,108),(120,122),(146,150),(168,172)]]
    region=(2*d*d>3*x).astype(int)+(d*d>2*x)
    m=min([len(z) for z in block]+[int(np.sum((region==r)&(v==s))) for r in (0,2) for s in (-1,1)])
    a,b,c,e=[z[:m] for z in block]
    assert len(np.unique(np.r_[a,b,c,e]))==4*m
    new=k.copy()
    for r,left,right in [(0,a,b),(2,c,e)]:
        pool=np.flatnonzero(region==r)
        others=np.setdiff1d(pool,np.r_[left,right])
        pos=k[pool[v[pool]==1]]
        neg=k[pool[v[pool]==-1]]
        new[left],new[right]=pos[:m],neg[:m]
        new[others]=np.r_[pos[m:],neg[m:]]
    def trial(X,Y):
        t=new.copy()
        if X<0:t[a],t[b]=new[b],new[a]
        if Y<0:t[c],t[e]=new[e],new[c]
        for r in (0,1,2):
            assert np.array_equal(np.bincount(t[region==r]),np.bincount(k[region==r]))
        z=mu(t)
        return int(z@apply(z))
    p,q,r,s=[trial(i,j) for i in (1,-1) for j in (1,-1)]
    assert p-q-r+s==-8*m*m
    return (n,len(d),W,int(matrix.trace()),W-int(matrix.trace()),int(abs(rows).sum()),
            int(abs(matrix.sum(axis=1)).sum()),m,p,q,r,s,len(mult),paired,int(rest.sum()))

if __name__=='__main__':
    ns=[141,430,900,1000,10000,100000,250000,500000,1000000,2000000]
    counts=sieve(isqrt(3*max(ns)**2))
    print("n,r,W,within,between,row_abs,profile_row_abs,m,pp,pm,mp,mm,pairs,paired,rest")
    for n in ns:print(*check(n,counts),sep=',')
