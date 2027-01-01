"""Integer starts, dyadic charging and direct oscillation counts. Python 3 + NumPy."""
from math import isqrt
from collections import deque
import numpy as np
def bad(s,W,h):
    lo,hi=deque(),deque()
    out=bytearray(len(s)+W)
    for i,x in enumerate(s):
        while lo and s[lo[-1]]>=x:lo.pop()
        while hi and s[hi[-1]]<=x:hi.pop()
        lo.append(i);hi.append(i)
        if lo[0]<i-W:lo.popleft()
        if hi[0]<i-W:hi.popleft()
        out[i]=int(s[hi[0]]-s[lo[0]]>=h)
    for i in range(len(s),len(s)+W):
        if lo and lo[0]<i-W:lo.popleft()
        if hi and hi[0]<i-W:hi.popleft()
        out[i]=int(bool(lo and hi) and s[hi[0]]-s[lo[0]]>=h)
    return out
def check(f,h,mode):
    n=h**3
    a=0;runs=[]
    S=[0]
    for i,x in enumerate(f,1):
        S.append(S[-1]+int(x))
        if abs(S[i]-S[a])==h:runs.append((a,i));a=i
    D=1
    while D<h:D*=2
    while D<2*h*h:
        chosen=[(a,b) for a,b in runs if D//2<b-a<=D and b-a<h*h]
        E=bad(S,2*D,h)
        if n==1000:
            for i,t in enumerate(E):
                v=S[max(0,i-2*D):i+1]
                assert t==int(bool(v) and max(v)-min(v)>=h)
        last=-1
        for a,b in chosen:
            start=a+2*D-D//2
            assert last<start and all(E[start:start+D//2])
            last=start+D//2-1
        assert len(chosen)*D//2<=sum(E)
        print(n,h,mode,D,len(runs),sum(b-a<h*h for a,b in runs),len(chosen),len(chosen)*D//2,sum(E),sep=',')
        D*=2
print('X,h,mode,D,hits,short,bin,allocated,exceptional')
for h in (10,40,80,100):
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
