"""Python 3, NumPy. Exact rational ranks and cuts, numerical Fourier diagnostics."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,gcd
from bisect import bisect_left,bisect_right
from itertools import accumulate
import sys
import numpy as np
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'grid_check.py').exists() else here.parent/'SmallGrid'))
from grid_check import sieve

def refresh(n,V,f):
    w=f.copy()
    while True:
        active=[i for i,x in enumerate(w) if x]
        if len(active)<2: return w
        gap={i:min(V[i]-V[active[j-1]] if j else n,
                   V[active[j+1]]-V[i] if j+1<len(active) else n)
             for j,i in enumerate(active)}
        changed=False
        h=1
        while h<max(gap.values()):
            for i,d in gap.items():
                if not w[i] or not h<d<=2*h: continue
                a=V[i]
                choices=(j for j in range(bisect_left(V,a-2*h),bisect_right(V,a+2*h)) if w[j]==-w[i])
                j=min(choices,key=lambda k:(abs(V[k]-a),k),default=None)
                if j is not None:
                    assert w[i]*w[j]==-1
                    w[i]=w[j]=0
                    changed=True
            h*=2
        if not changed: return w

def ranks(n,V):
    Q=F(16,9)
    parts=[]
    for a in V:
        z=F(a**4,3*n**4)
        i=next(i for i in (-2,-1,0,1) if z<Q**(i+1))
        r=z/Q**i
        assert 1<r<Q
        parts.append((i,r))
    lower=sorted({min(r,Q/r) for i,r in parts if r*r!=Q})
    q=1<<(2*len(V)+2).bit_length()
    ticks={r:j*q//(2*(len(lower)+1)) for j,r in enumerate(lower,1)}
    ticks.update({Q/r:q-v for r,v in list(ticks.items())})
    J=[i*q+(q//2 if r*r==Q else ticks[r]) for i,r in parts]
    assert J==sorted(set(J))
    return q,J

def test(n):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in V]
    q,J=ranks(n,V)
    N=6*q
    cuts=[(bisect_right(V,3*n*n//(2*a)),bisect_right(V,2*n*n//a)) for a in V]
    assert cuts==[(bisect_right(J,-q-j),bisect_left(J,q-j)) for j in J]
    assert all(bisect_right(J,b)==bisect_left(J,b) for j in J for b in (-q-j,q-j))
    def form(w):
        p=list(accumulate(w,initial=0))
        return p[-1]**2+sum(z*(p[j]-p[i]) for z,(i,j) in zip(w,cuts))
    choices=[t for t in range((132*n+9999)//10000,134*n//10000+1)
             if mu[t] and gcd(t,7*11*13*83*97)==1]
    T=max(([t for t in choices if mu[t]==s] for s in (1,-1)),key=len)
    m=len(T)//2
    T=T[:2*m]
    worlds=[]
    for A,B in ((0,0),(1,0),(0,1),(1,1)):
        gone=set()
        for i,t in enumerate(T):
            a=(91 if (A if i<m else B) else 77)*t
            assert mu[a]==mu[t]==-mu[a+6*t]
            gone.update((a,a+6*t))
        assert len(gone)==4*m and gone.issubset(V)
        worlds.append(form([0 if a in gone else z for a,z in zip(V,f)]))
    a,b,c,d=worlds
    assert a-b-c+d==-2*m*m
    k=np.arange(1,N//2)
    sign=np.array([0,1,1,0,-1,-1])[k%6]
    weight=np.sqrt(3)/N/np.tan(np.pi*k/N)
    assert np.all((sign!=0)==((N//np.gcd(k,N))%3==0))
    for label,w in [('full',f),('refresh',refresh(n,V,f))]:
        X=np.zeros(N)
        X[J]=w
        M=sum(w)
        D=sum(map(abs,w))
        assert M==sum(f)
        G=np.fft.rfft(X)[1:-1]
        P=sign*(G**2).real
        main=4*M*M/3
        low=main+np.dot(weight[:q-1],P[:q-1])
        high=np.dot(weight[q-1:],P[q-1:])
        W=form(w)
        assert abs(low+high-W)<1e-5 and abs(high)<=2*D
        pref=main/weight[0]+np.cumsum(P[:q-1])
        score=np.max(abs(pref)/(n*np.sqrt(k[:q-1])))
        print(n,label,N,D,M,W,round(low,5),round(high,5),round(score,6),m,a-b-c+d,sep=',')

print('n,policy,N,D,M,W,low_with_main,high,prefix_ratio,batch,mixed')
for n in (900,5000,10000,50000,100000,200000):
    test(n)
