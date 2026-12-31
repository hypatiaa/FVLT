"""Python plus NumPy. Raw forward FFT. Diagnostics use D=2 separately."""
import numpy as np


def audit(n):
    N=4*n
    h,b,D=32,256,2
    mu=np.ones(N+1,dtype=np.int64)
    primes=np.ones_like(mu)
    for p in range(2,N+1):
        if primes[p]:
            primes[p::p]=0
            mu[p::p]*=-1
            mu[p*p::p*p]=0
    m=np.arange(1,N+1)
    k=np.minimum(np.arange(N),N-np.arange(N))
    chord=2*np.sin(np.pi*k/N)
    mask=b*chord<=2*D
    assert 4*h*D<=b
    assert min(abs(np.fft.fft((m<=h).astype(float)))[mask])>=h/2
    for label,values in [('mu',mu[m]),('support',abs(mu[m]))]:
        f=values*(m>n)*np.isin(m%6,[1,5])
        def P(x): return float((abs(np.fft.fft(x)[mask])**2).sum())
        E=0.
        M=0
        for r in [1,5]:
            x=f*(m%6==r)
            sums=np.sum([np.roll(x,-j) for j in range(h)],axis=0)
            assert np.array_equal(sums,np.convolve(x,np.ones(h,dtype=int),'full')[h-1:])
            moment=int(sums@sums)
            assert h*h*P(x)<=4*N*moment+1e-6
            E+=P(x)
            M+=moment
        details=0.
        for j in range(6):
            q=3*2**j
            layer=detail=0.
            for r in range(q):
                g=f*(m%q==r)
                layer+=P(g)
                detail+=P(g*np.where(m%(2*q)==r,1,-1))
            assert np.isclose(E+details,2**j*layer)
            print(n,label,q,round(E/N**2,8),round(details/N**2,8),round(2**j*layer/N**2,8),M,sep=',')
            details+=2**j*detail

print('n,signal,q,E3_over_N2,weighted_details_over_N2,weighted_layer_over_N2,total_window_moment')
for n in (900,10000): audit(n)
