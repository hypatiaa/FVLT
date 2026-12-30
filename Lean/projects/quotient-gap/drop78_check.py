"""Absolute mixed differences and every translated mask on the balanced clock."""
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

def refresh(n,V,f,pairs):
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
                    pairs.append((i,j,h))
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



def audit(n):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[int(mu[a]) for a in V]
    pairs=[]
    g=refresh(n,V,f,pairs)
    p=[s-t for s,t in zip(f,g)]
    assert sorted(j for i,k,_ in pairs for j in (i,k))==[i for i,v in enumerate(p) if v]
    assert sum(p)==0
    def K(i,j):return int(3*n*n<2*V[i]*V[j]<=4*n*n)
    def form(a,b):
        pref=list(accumulate(b,initial=0))
        return sum(a)*sum(b)+sum(x*(pref[bisect_right(V,2*n*n//v)]-
            pref[bisect_right(V,3*n*n//(2*v))]) for v,x in zip(V,a))
    W,G,X,R=form(f,f),form(g,g),form(p,g),form(p,p)
    assert W==G+2*X+R
    total=absdiff=work=0
    for level in sorted(set(h for _,_,h in pairs)):
        tail=[a for a in pairs if a[2]>=level]
        anchors=sorted(V[a] for a,b,h in tail)
        assert all(y-x>level for x,y in zip(anchors,anchors[1:]))
        work+=len(tail)
        cost=0
        for i,j,h in pairs:
            if h!=level:continue
            assert h<abs(V[i]-V[j])<=2*h
            for a,b,k in tail:
                v=(K(i,a)-K(j,a)-K(i,b)+K(j,b))*p[i]*p[a]
                total+=v*(1+(k>h))
                cost+=abs(v)*(1+(k>h))
        assert cost<=32*len(tail)
        absdiff+=cost
    assert R==total and abs(R)<=absdiff<=32*work<=96*n
    q,J=assign(n,V,[f,g],1<<((n.bit_length()-1)//2))
    N=6*q
    pos=np.asarray(J,dtype=np.int64)
    weights=np.asarray(p,dtype=np.int64)
    Y=np.zeros(N,dtype=np.int64)
    for i,x in enumerate(weights):
        if x:np.add.at(Y,(pos+pos[i])%N,x*weights)
    # Twice the half-endpoint mask reading, centered at each tick.
    T=np.concatenate([Y,Y,Y])
    P=np.cumsum(T)
    t=np.arange(N,2*N)
    readings=2*(P[t+q-1]-P[t-q])+T[t-q]+T[t+q]
    assert readings[0]==2*R and max(abs(readings))<=192*n
    d=N
    folds=[]
    while d>=3:
        folds.append(F(int(readings[::d].sum()),2*(N//d)))
        d//=2
    folds.append(F(0))
    digits=[a-b for a,b in zip(folds,folds[1:])]
    assert sum(digits)==R and max(folds)-min(folds)<=192*n
    print(n,len(pairs),work,W,2*X,R,G,absdiff,N,F(int(max(abs(readings))),2),max(folds)-min(folds),' '.join(map(str,digits)),sep=',')

print('n,pairs,width_tail_sum,full,twice_mixed,removed,surviving,absolute_differences,N,max_shift,max_band,removed_digits')
for n in (40,251,400,900,2045,4096,5000,10000):audit(n)
