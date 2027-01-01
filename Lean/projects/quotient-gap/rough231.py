"""Exact integer audit of the coarsest split. Python 3 with NumPy."""
from math import isqrt
import numpy as np
def test(h):
    X=h**3
    top=isqrt(3*X*X)
    L=1<<((h*h).bit_length()-2)
    # integer approximation to log X, from bit length
    W=(X.bit_length()-1)*7//10
    assert 4**25*L**25>=X**16
    mu=np.ones(top+1,dtype=np.int8)
    prime=np.ones(top+1,dtype=bool);prime[:2]=False
    for p in range(2,top+1):
        if prime[p]:
            prime[2*p::p]=False
            mu[p::p]*=-1
            if p*p<=top:mu[p*p::p*p]=0
    mu[::2]=0;mu[::3]=0
    g=mu.copy(); I=np.flatnonzero(mu[X+1:])+X+1
    g[I]=np.random.default_rng(X).permutation(mu[I])
    cuts=list(range(X+L,top+L,2*L))
    cuts=[b for b in cuts if b-L<top]
    rows=np.zeros((len(cuts),4,5),dtype=np.int64)
    for i,b in enumerate(cuts):
        x=I[(b-L<I)&(I<=b)][:,None]
        y=I[(b<I)&(I<=b+L)][None,:]
        m=np.gcd(x,y); r=x//m; s=y//m
        t=s-r
        assert np.all(t%2==0)
        d=prime[m].astype(int)+prime[r]+prime[s]
        v=mu[x]*mu[y];u=g[x]*g[y]
        assert np.array_equal(mu[r]*mu[s],v)
        assert np.all(v[d==3]==1)
        assert int(v.sum())==int(mu[x].sum())*int(mu[y].sum())
        for j in range(4):
            sel=(d==j)&(t<=2*W**j)
            rows[i,j]=[int(sel.sum()),int((sel&(t>2)).sum()),int(v[sel].sum()),int(u[sel].sum()),int((d==j).sum())]
    for j in range(4):
        print(X,L,W,len(cuts),j,2*W**j,*rows[:,j].sum(axis=0),rows[:,j,0].max(),sep=',')
print('X,L,W,cuts,primes,cap,kept,beyondTwo,actual,shuffle,allInClass,maxAtCut')
for h in [16,32,64,100]:test(h)
