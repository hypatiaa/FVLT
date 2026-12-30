"""Actual squarefree population. Python 3, NumPy, SciPy. No learned or random inputs."""
from math import gcd,isqrt
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching,breadth_first_order

def sieve(H):
    prime=np.ones(H+1,bool)
    mu=np.ones(H+1,np.int8)
    for p in range(2,H+1):
        if prime[p]:
            prime[2*p::p]=False
            mu[p::p]*=-1
            mu[p*p::p*p]=0
    mu[::2]=mu[::3]=0
    return mu,prime

def actual(n,mu):
    H=isqrt(3*n*n)
    d=np.flatnonzero(mu[n+1:H+1])+n+1
    v=mu[d].astype(np.int64)
    F=np.r_[0,v.cumsum()]
    f=F[-1]+F[np.searchsorted(d,2*n*n//d,'right')]-F[np.searchsorted(d,3*n*n//(2*d),'right')]
    if n<2000:
        twice=2*d[:,None]*d
        assert np.array_equal(f,(1+((3*n*n<twice)&(twice<=4*n*n)))@v)
    return H,d,v,f

def flow(n,d,v,f,W,local):
    # Pair sorted row levels, with zero-valued dummy entries on the smaller side.
    group=16*(d-n)//n if local else np.zeros_like(d)
    cost=dual=used=proper=0
    rows=[]
    for g in np.unique(group):
        left=np.flatnonzero((group==g)&(v==1))
        right=np.flatnonzero((group==g)&(v==-1))
        size=max(len(left),len(right))
        def order(ids):
            tab=np.r_[ids,np.full(size-len(ids),len(d),dtype=np.int64)]
            return tab[np.argsort(np.r_[f,0][tab],kind='stable')]
        a,b=order(left),order(right)
        real=(a<len(d))&(b<len(d))
        i,j=a[real],b[real]
        used+=len(i)
        proper+=int((np.gcd(d[i],d[j])>1).sum())
        if local:assert (95*np.maximum(d[i],d[j])<=101*np.minimum(d[i],d[j])).all()
        rows.extend((a[a<len(d)],b[b<len(d)]))
        u,z=np.r_[f,0][a],np.r_[f,0][b]
        value=int(abs(u-z).sum())
        # Each integer level cut must pay its imbalance. Equality certifies optimality.
        low=min(int(u.min()),int(z.min()))
        length=max(int(u.max()),int(z.max()))-low+1
        delta=(np.bincount(u-low,minlength=length)-np.bincount(z-low,minlength=length)).cumsum()
        bound=int(abs(delta).sum())
        assert value==bound and -int(delta.sum())==int(u.sum()-z.sum())
        cost+=value
        dual+=bound
    assert np.array_equal(np.sort(np.concatenate(rows)),np.arange(len(d)))
    assert cost==dual and cost>=abs(W)
    return used,proper,cost

def edges(n,H,d,v,mu,B):
    # Every eligible edge has a unique reduced pair a,b with k=gcd(ak,bk)>1.
    L=[]; R=[]
    for a in np.flatnonzero(mu[2:B+1])+2:
        for b in range(a+1,min(B,101*a//95)+1):
            if mu[a]!=-mu[b] or gcd(int(a),b)!=1:continue
            k=np.arange(max(2,n//a+1),H//b+1,dtype=np.int64)
            k=k[(mu[k*a]!=0)&(mu[k*b]!=0)]
            if not k.size:continue
            x,y=k*a,k*b
            good=mu[x]==1
            L.append(np.where(good,x,y))
            R.append(np.where(good,y,x))
    pos,neg=np.flatnonzero(v>0),np.flatnonzero(v<0)
    if not L:return pos,neg,np.array([],dtype=int),np.array([],dtype=int)
    i=np.searchsorted(d[pos],np.concatenate(L))
    j=np.searchsorted(d[neg],np.concatenate(R))
    assert np.array_equal(d[pos[i]],np.concatenate(L)) and np.array_equal(d[neg[j]],np.concatenate(R))
    return pos,neg,i,j

def matching(n,H,d,v,f,mu,prime,B,W):
    pos,neg,i,j=edges(n,H,d,v,mu,B)
    A=csr_matrix((np.ones(len(i),np.int8),(i,j)),shape=(len(pos),len(neg)))
    assert A.nnz==len(i)
    left=maximum_bipartite_matching(A,perm_type='column')
    right=np.full(len(neg),-1,dtype=int)
    p=np.flatnonzero(left>=0)
    q=left[p]
    right[q]=p
    # Alternating reachability gives an independent upper certificate, a vertex cover.
    origin=len(d)
    roots=np.flatnonzero(left<0)
    x=np.r_[i,len(pos)+q,np.full(len(roots),origin)]
    y=np.r_[len(pos)+j,p,roots]
    G=csr_matrix((np.ones(len(x),np.int8),(x,y)),shape=(origin+1,origin+1))
    hit=np.zeros(origin+1,bool)
    hit[breadth_first_order(G,origin,directed=True,return_predecessors=False)]=True
    coverL,coverR=~hit[:len(pos)],hit[len(pos):origin]
    assert np.all(coverL[i]|coverR[j]) and coverL.sum()+coverR.sum()==len(p)
    u,t=pos[p],neg[q]
    assert len(np.unique(np.r_[u,t]))==2*len(p)
    a,b=d[u],d[t]
    k=np.gcd(a,b)
    assert np.all((k>1)&(np.maximum(a,b)<=k*B)&(95*np.maximum(a,b)<=101*np.minimum(a,b)))
    assert not (prime[a]|prime[b]).any()
    unused=np.ones(len(d),bool);unused[u]=unused[t]=False
    paired=f[u]-f[t]
    rest=(v*f)[unused]
    assert int(paired.sum()+rest.sum())==W
    return len(i),len(p),len(rest),int(paired.sum()),int(rest.sum()),int(abs(paired).sum()+abs(rest).sum())

if __name__=='__main__':
    ns=[430,900,1000,10000,100000,250000,500000,1000000,2000000]
    mu,prime=sieve(isqrt(3*max(ns)**2))
    print('n,active,primes,sign_sum,W,local_pairs,local_shared,local_cost,free_pairs,free_shared,free_cost,cap,edges,max_pairs,unused,paired_W,unused_W,certificate_cost')
    for n in ns:
        H,d,v,f=actual(n,mu)
        W=int(v@f)
        fields=(n,len(d),int(prime[d].sum()),int(v.sum()),W,*flow(n,d,v,f,W,True),*flow(n,d,v,f,W,False))
        for B in [101,1001]:
            print(*fields,B,*matching(n,H,d,v,f,mu,prime,B,W),sep=',',flush=True)
