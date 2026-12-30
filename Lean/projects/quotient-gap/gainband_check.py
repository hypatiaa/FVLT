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

def assign(n,V,W,H):
    Q=F(16,9)
    order=[]
    for idx,a in enumerate(V):
        z=F(a**4,3*n**4)
        i=next(i for i in (-2,-1,0,1) if z<Q**(i+1))
        r=z/Q**i
        assert 1<r<Q and r*r!=Q
        order.append((min(r,Q/r),idx,i,1 if r*r<Q else -1))
    order.sort()
    assert len(set(o[0] for o in order))==len(V)
    D=len(V)
    d=3*H
    q=1<<(8*H*((D+H-1)//H)-1).bit_length()
    J=[0]*D
    Y=np.zeros((2,d),dtype=np.int64)
    W=np.array(W,dtype=np.int64)
    t=np.arange(d)[:,None]
    for start in range(0,D,H):
        part=order[start:start+H]
        idx=np.array([o[1] for o in part])
        sign=np.array([o[3] for o in part])
        ticks=np.array([o[2]+int(o[3]<0) for o in part])*q
        base=4*start+1+np.arange(len(part))
        proposed=ticks+(base+t)*sign
        weights=W[:,idx]
        dots=sum(Y[i,proposed%d]@weights[i] for i in range(2))
        j=int(dots.argmin())
        assert d*int(dots[j])<=int(Y.sum(axis=1)@weights.sum(axis=1))
        for i in range(2):
            np.add.at(Y[i],proposed[j]%d,weights[i])
        for v,k in zip(idx,proposed[j]): J[v]=int(k)
    assert J==sorted(set(J)) and 2*3*q>=W.size
    assert d*int((Y*Y).sum())-int((Y.sum(axis=1)**2).sum())<=2*d*int((W*W).sum())
    return q,J

def test(n,H):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in V]
    g=refresh(n,V,f)
    q,J=assign(n,V,[f,g],H)
    bounds=[(bisect_right(V,3*n*n//(2*a)),bisect_right(V,2*n*n//a)) for a in V]
    assert bounds==[(bisect_right(J,-q-j),bisect_left(J,q-j)) for j in J]
    assert all(bisect_right(J,b)==bisect_left(J,b) for j in J for b in (-q-j,q-j))
    N=6*q
    h=3*H
    for policy,w in [('full',f),('refresh',g)]:
        X=np.zeros(N,dtype=np.int64)
        X[J]=w
        D=sum(map(abs,w))
        M=sum(w)
        p=list(accumulate(w,initial=0))
        W=M*M+sum(z*(p[j]-p[i]) for z,(i,j) in zip(w,bounds))
        def Y(d): return X.reshape(-1,d).sum(axis=0)
        def U(d):
            y=Y(d)
            return F(int(y@y),N//d)
        E=U(h)-U(1)
        prev=F(M*M,3)
        d=3
        absolute=cost=0
        entries=[]
        while d<=h:
            r=N//d
            y=Y(d)
            radius=d//3
            center=d+(-np.arange(d))%d
            pref=np.r_[0,np.tile(y,3).cumsum()]
            v=2*(pref[center+radius]-pref[center-radius+1])
            v+=y[(center-radius)%d]+y[(center+radius)%d]
            assert r%6 in (2,4)
            partial=F(2*(r//3)*M*M+int(v@y),2*r) if r%6==2 else F(2*(r//3+1)*M*M-int(v@y),2*r)
            c=partial-prev
            e=U(d)-U(d//3)
            if d>3: e-=U(d//2)-U(d//6)
            assert abs(c)<=d*e
            absolute+=abs(c)
            if e: cost+=c*c/e
            entries.append(str(c))
            d*=2
            prev=partial
        A=prev-F(M*M,3)
        assert E<=2*h and absolute<=h*E and cost<=h*h*E
        print(n,policy,H,N,D,M,W,h,E,A,absolute,cost,W-A,':'.join(entries),sep=',')

print('n,policy,H,N,D,M,W,max_period,nonconstant_energy,signed_band,absolute_band,unpaired_cost,remaining,terms_from_3')
for n in (40,900,5000,10000,50000,100000,200000):
    for H in sorted({1<<((n.bit_length()-1)//k) for k in (2,3)}):
        test(n,H)
