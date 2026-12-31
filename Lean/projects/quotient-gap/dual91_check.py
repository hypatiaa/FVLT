"""Run with Python and numpy. Integer duality, numerical Fejer diagnostics."""
import numpy as np

def root(n,p,q):
    x=int(n**(p/q))
    assert x**q<=n**p<(x+1)**q
    return x

def audit(n):
    b=root(n,9,20)
    K=root(n,3,5)
    mu=np.ones(4*n+1,dtype=np.int64)
    prime=np.ones_like(mu)
    for p in range(2,len(mu)):
        if prime[p]:
            prime[p::p]=0
            mu[p::p]*=-1
            mu[p*p::p*p]=0
    m=np.arange(n+1,4*n+1)
    theta=np.log(m/n)/2
    N=1<<(32*n).bit_length()
    k=np.arange(K+1)
    for r in (1,5):
        f=mu[m]*(m%6==r)
        pref=np.r_[0,np.cumsum(f)]
        sums=pref[b:b+2*n+1]-pref[:2*n+1]
        votes=np.where(sums<0,-1,1)
        d=np.zeros_like(f)
        d[:len(votes)]+=votes
        d[b:b+len(votes)]-=votes
        w=np.cumsum(d)
        total=np.abs(sums).sum()
        assert total==f@w and np.max(np.abs(w))<=b and w[-1]==0
        grid=np.interp(np.arange(N)/N,np.r_[0,theta,1],np.r_[0,w,0])
        a=np.fft.rfft(grid)[:K+1]/N*(1-k/(K+1))
        a[1:]*=2
        assert np.vdot(a,a).real<=2*b*b+1e-8
        F=np.zeros(K+1,dtype=complex)
        g=np.empty_like(theta)
        for i in range(0,len(m),512):
            ix=slice(i,i+512)
            W=np.exp(2j*np.pi*np.outer(theta[ix],k))
            F+=np.einsum('i,ij->j',f[ix],W)
            g[ix]=np.einsum('ij,j->i',W,a).real
        assert abs(f@g-(a@F).real)<1e-6
        assert abs(total-f@g)<=np.abs(w-g).sum()+1e-6
        print(n,b,K,r,total,int(f@w),int(f.sum()),round(np.vdot(F,F).real,5),
              round(f@g,5),round(np.max(np.abs(w-g))/b,7),sep=',')
if __name__=='__main__':
    print('n,b,K,r,absolute,dual,constant,power,fejer_pair,relative_sup_error')
    for n in (900,3000,10000): audit(n)
