"""Run alongside overlap_check.py. NumPy, integer cut sums, no sign fitting."""
from overlap_check import sieve,check,isqrt,np
from collections import Counter
from itertools import product
# Full tetrads have 0 column parity and 0 GF(4) label. Fix the
# 3-column empty and use the 2-column as a parity check only.
def lift(x):
    return sum(15 << (4*j) for j in range(6) if ((x<<2)|(x.bit_count()%2))>>j&1)
def mog(word):
    cols=[(word>>(4*j))&15 for j in range(6)]
    top=sum(c&1 for c in cols)%2
    # Each selected column is all four entries 0,1,w,w+1.
    return all(c.bit_count()%2==top and (c in (0,15)) for c in cols)
idx=np.arange(16)
assert len(set(map(lift,range(16))))==16 and all(mog(lift(x)) for x in range(16))
assert all(lift(x)^lift(y)==lift(x^y) for x,y in product(range(16),repeat=2))
weights=[lift(h).bit_count() for h in range(16)]
assert Counter(weights)=={0:1,8:10,16:5}
W=np.array([[(-1)**((x&y).bit_count()) for x in range(16)] for y in range(16)],dtype=np.int64)
def gram(n):
    h=isqrt(3*n*n)
    d=np.flatnonzero(m[n+1:h+1])+n+1
    f=U[h]-U[n]+U[np.minimum(h,2*n*n//d)]-U[np.maximum(n,3*n*n//(2*d))]
    bins=16*(d-n)//n
    key=sum((d%p==0).astype(np.int64)<<j for j,p in enumerate([5,7,11,13]))
    G=np.zeros((16,16),dtype=np.int64)
    for b in np.unique(bins):
        a=bins==b
        y=f[a];k=key[a];s=m[d[a]]
        lo=min(y.min(),0);size=max(y.max(),0)-lo+1
        z=np.zeros((16,size),dtype=np.int64)
        np.add.at(z,(k,y-lo),s)
        z[:,-lo]-=z.sum(axis=1)
        state=z.cumsum(axis=1)[:,:-1]
        G+=state@state.T
    return int(abs(f).sum()),G

def run(n):
    D,G=gram(n)
    Q=int(G.trace())
    E=int(G.sum())
    spec=(W@G@W.T).diagonal()
    assert spec[0]==E and sum(spec)==16*Q
    z=[2*(Q-G[idx,idx^h].sum()) for h in range(16)]
    z8,z16=[sum(v for v,w in zip(z,weights) if w==k) for k in [8,16]]
    assert z8+z16==32*Q-2*E
    ref=check(n,U,m)
    assert [D,E]==[ref[6],ref[8]]
    allsigns=np.array(list(product([1,-1],repeat=15)),dtype=np.int64)
    A=np.column_stack([np.ones(len(allsigns),dtype=np.int64),allsigns])
    e=((A@G)*A).sum(axis=1)
    if n==145:
        assert (D,Q,E,int(spec[15]))==(368,690,560,1108)
    print(n,D,Q,E,z8,z16,32*Q-6*D,*spec[[1,2,4,8,15]],(E-int(spec[15]))//4,spec.max(),int((spec>3*D).sum()),e.max(),int((e>3*D).sum()),sep=',')

if __name__=='__main__':
    import sys
    ns=[40,41,145,193,1065,12397,16069,50000,250000,1000000,2000000]
    m=sieve(isqrt(3*max(ns)**2));U=m.cumsum()
    if '--search' in sys.argv:
        for n in range(2,30001):
            D,G=gram(n)
            if max((W@G@W.T).diagonal()[[1,2,4,8]])>3*D:
                print(n,D,G.sum(),(W@G@W.T).diagonal(),G.diagonal())
                break
    else:
        print('n,D,Q,E,Z8,Z16,required,flip5,flip7,flip11,flip13,flipParity,evenOddProduct,maxWalsh,failWalsh,maxAll,failAll')
        for n in ns:run(n)
