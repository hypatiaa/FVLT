"""Python plus NumPy. Raw forward FFT. Diagnostics use D=2 separately."""
import numpy as np
from math import log

def audit(n):
    N=4*n
    b=int(n**.45)
    assert b**20 <= n**9 < (b+1)**20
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
    def windows(x,h):
        P=np.r_[0,np.cumsum(np.r_[x,x[:h]])]
        return P[h:h+N]-P[:N]
    gain=np.fft.fft((np.arange(N)<b).astype(float)).conjugate()
    for r in (1,5):
        f=mu[1:]*(m>n)*(m%6==r)
        F=np.fft.fft(f)
        q=windows(f,b)
        main=q[n:3*n+1]
        assert all(main[t-n]==sum(f[t:t+b]) for t in range(n,3*n+1))
        assert np.max(abs(np.fft.ifft(F*gain)-q))<1e-8
        P=abs(F)**2
        assert abs(np.sum(P*abs(gain)**2)-N*int(q@q))<1e-4
        for kind,D in [('diagnostic',2.),('theorem',log(n)**16)]:
            lo=b*chord<=2*D
            high=float(sum((P*abs(gain)**2)[~lo])/N)
            assert high<=b*b*int(f@f)/D**2+1e-6
            h=int(b/(4*D))
            u=windows(f,h)
            assert (h/2)**2*sum(P[lo])<=N*int(u@u)+1e-5
            print(n,b,r,kind,int(abs(main).sum()),int(q@q),int(lo.sum()),round(high,5),h,sep=',')
print('n,b,r,threshold,absolute,cyclic_square,low_modes,high_square,short_h')
for n in (900,3000,10000): audit(n)
