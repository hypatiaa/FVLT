"""Python 3 + NumPy. Integer gap counts and rational smoothing versus complex FFT."""
import numpy as np
from fractions import Fraction as F
from math import isqrt
from collections import Counter
def lens(l,a,b):
    return max(0,min(b,l-a)-max(a,l-b))
def weight(l,r):
    return 2*lens(l,r,3*r)+lens(l,2*r,4*r)
def scales(h,N):
    return [1<<i for i in range(N.bit_length()) if h<=8*(1<<i) and 2*(1<<i)<=N]
for l in range(4,4097):
    assert sum(F(weight(l,r),4*r) for r in scales(4,l))==1
def check(f,h,mode):
    N=len(f)
    S=np.r_[0,np.cumsum(f,dtype=np.int64)]
    times=np.flatnonzero(S%h==0)
    gaps=Counter(int(b-a) for a,b in zip(times,times[1:]) if S[a]!=S[b])
    resets=state=0
    for x in f:
        state+=int(x)
        if abs(state)==h:
            state=0;resets+=1
    assert resets==sum(gaps.values())
    t=np.arange(N+1)
    a=np.maximum.accumulate(np.where(S%h==0,t,-2*N))
    b=np.minimum.accumulate(np.where(S%h==0,t,3*N)[::-1])[::-1]
    b=np.r_[b[1:],3*N]
    left=S[a.clip(0,N)]//h%2
    right=S[b.clip(0,N)]//h%2
    M=1<<(2*N+1).bit_length()
    nu=np.fft.fftfreq(M)
    k=(h-1).bit_length()
    exact=smooth=F(0)
    low=dc=unsigned=0.
    for r in scales(h,N):
        m=1+r//(4*k)
        u=np.ones(1,dtype=object)
        for _ in range(2*k):u=np.convolve(u,np.ones(m,dtype=object))
        ker=np.fft.fft(np.ones(m)/m,n=M)**(2*k)
        w=np.array([sum(count*weight(l+i,r) for l,count in gaps.items()) for i in range(len(u))],dtype=object)
        q=F(int(u@w),4*r*m**(2*k))
        full=0.;direct=0
        for A,B,c in [(r,3*r,2),(2*r,4*r,1)]:
            L=(t-a>=A)&(t-a<B)
            R=(b-t>A)&(b-t<=B)
            direct+=c*int(np.count_nonzero(L&R&(left!=right)))
            unsigned+=c*int(np.count_nonzero(L&R))/(4*r)
            for bit in (0,1):
                x=np.fft.fft(L&(left==bit),n=M)
                y=np.fft.fft(R&(right!=bit),n=M)
                v=(x.conj()*y*ker).real*(c/(4*r*M))
                full+=v.sum()
                dc+=v[0]
                low+=v[np.abs(nu)*m<1].sum()
        assert direct==w[0] and abs(full-float(q))<1.e-7
        exact+=F(direct,4*r)
        smooth+=q
    assert exact==resets and 3*resets<=8*smooth and smooth<=3*resets
    assert abs(float(smooth)-low)<=24*(N+1)/h**3+1.e-7
    print(h**3,h,mode,N,resets,exact,unsigned,smooth,float(smooth),low,dc,low-dc,abs(low-float(smooth)),sep=',',flush=True)
print('X,h,mode,N,resets,exact,unfilteredVisits,smoothRational,smooth,low,dc,lowNonzero,error')
for h in (10,20,40):
    X=h**3;U=isqrt(3*X*X)
    mu=np.ones(U+1,dtype=np.int8)
    pr=np.ones(U+1,dtype=bool)
    for p in range(2,isqrt(U)+1):
        if pr[p]:pr[p*p::p]=False
    for p in np.flatnonzero(pr[2:])+2:
        mu[p::p]*=-1
        if p*p<=U:mu[p*p::p*p]=0
    mu[::2]=0;mu[::3]=0
    f=mu[X+1:]
    I=np.flatnonzero(f)
    check(f,h,'actual')
    g=f.copy()
    g[I]=np.random.default_rng(X).permutation(f[I])
    check(g,h,'permuted')
    g[I]=np.sort(f[I])
    check(g,h,'cluster')
    j=np.arange(len(I))
    g[I]=np.where(j<h-1,1,2*((j-h+1)//(2*h-2)%2)-1)
    check(g,h,'oscillator')
    r=1<<(h-1).bit_length()
    loop=np.zeros(4*r,dtype=np.int8)
    loop[0]=1;loop[-1]=-1
    side=np.tile(loop,(len(f)-h)//(8*r))
    check(np.r_[side,np.ones(h,dtype=np.int8),side],h,'twoLevels')
