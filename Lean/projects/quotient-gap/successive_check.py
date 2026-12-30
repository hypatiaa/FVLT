"""Exact rational progression. NumPy DFT is a separate floating cross-check."""
# Sieve import, refresh and rank conventions from clock_check.py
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
    k=np.arange(1,N//2)
    weight=np.sqrt(3)/N/np.tan(np.pi*k/N)*np.array([0,1,1,0,-1,-1])[k%6]
    conductor=N//np.gcd(N,k)
    for policy,g in [('full',f),('refresh',refresh(n,V,f))]:
        D=sum(map(abs,g))
        M=sum(g)
        p=list(accumulate(g,initial=0))
        W=M*M+sum(z*(p[bisect_right(V,2*n*n//a)]-p[bisect_right(V,3*n*n//(2*a))]) for z,a in zip(g,V))
        X=np.zeros(N,dtype=np.int64)
        X[J]=g
        S=np.fft.rfft(X)[1:-1]
        C=np.bincount(conductor,weights=weight*(S**2).real,minlength=N+1)
        E=np.bincount(conductor,weights=2*abs(S)**2/N,minlength=N+1)
        def fold(d):
            return X.reshape(-1,d).sum(axis=0)
        def energy(d):
            y=fold(d)
            return F(int(y@y),N//d)
        d=N
        levels=[]
        while d>=3:
            r=N//d
            m=1 if r==1 else 2
            y=fold(d)
            # Count twice the narrow (m=1) or wide (m=2) window.
            radius=(m*d-1)//6
            center=d+(-np.arange(d))%d
            pref=np.r_[0,np.tile(y,3).cumsum()]
            v=2*(pref[center+radius+1]-pref[center-radius])
            if m*d%6==0:
                v+=y[(center-radius-1)%d]+y[(center+radius+1)%d]
            if r%6==4:
                partial=F(2*(r//3+1)*M*M-int(v@y),2*r)
            else:
                partial=F(2*(r//3)*M*M+int(v@y),2*r)
            proj=energy(d)-energy(d//3)
            if d>3: proj-=energy(d//2)-energy(d//6)
            levels.append((d,partial,proj))
            d//=2
        prev=F(M*M,3)
        rows=[]
        for d,partial,e in reversed(levels):
            c=partial-prev
            assert abs(float(c)-C[d])<1e-6 and abs(float(e)-E[d])<1e-6 and e>=0
            assert e or not c
            rows.append((d,c,e))
            prev=partial
        assert M*M+prev==W and sum(e for _,_,e in rows)<=D
        budget=F()
        A=F()
        for i in range(len(rows)-1,-1,-2):
            d,c,e=rows[i]
            u,v=rows[i-1][1:] if i else (0,0)
            a=c+u+(F(4*M*M,3) if d==N else 0)
            b=e+v+(D if d==N else 0)
            assert b or not a
            cost=a*a/b if b else F()
            budget+=cost
            A+=a
            print(n,policy,N,D,M,W,d,c,u,e+v,a,cost,round(float(cost/n),7),sep=',')
        assert A==W and abs(W)<=D+budget/2
print('n,policy,N,D,M,W,d,C_d,C_previous,E_block,signed_with_main,cost,cost_over_n')
for n in (40,900,5000,10000,50000,100000,200000):
    test(n)
