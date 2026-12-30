"""Adaptive compression on the fixed clock. Sieve and balanced assignment as in GainBand."""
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


def fold(t,d,N):
    r=N//d
    k=min(t%d,(-t)%d)
    if r==1: return F(2*(6*k<d)+(6*k==d),2)
    b=2*(3*k<d)+(3*k==d)
    assert r%6 in (2,4)
    return F(2*(r//3)+b if r%6==2 else 2*(r//3+1)-b,2*r)


def compress(n,A,u,b):
    """No value of the original form is passed in or computed here."""
    X=[]; Y=[]; prior=[0]
    orig=list(accumulate(u,initial=0))
    r=peak=cost=0
    bins={}
    for a,z in zip(A,u):
        key=((a-n-1)//b,int(2*a*a>3*n*n)+int(a*a>2*n*n))
        bins.setdefault(key,{-1:[],1:[]})[z].append(a)
    processed=0
    for signs in bins.values():
        def prefix(t):
            return prior[bisect_right(X,t)]+orig[max(processed,bisect_right(A,t))]-orig[processed]
        selected=[]
        for z,I in signs.items():
            m=len(I)
            if not m: continue
            scores=[2*z*(prefix(2*n*n//a)-prefix(3*n*n//(2*a))) for a in I]
            assert max(scores)-min(scores)<=12*b
            total=sum(scores)
            changes=[m*w-total for w in scores]
            assert sum(changes)==0 and max(map(abs,changes))<=12*b*b
            _,a,delta=min((abs(r+d),a,d) for d,a in zip(changes,I))
            r+=delta
            cost+=abs(delta)
            peak=max(peak,abs(r))
            assert peak<=12*b*b
            selected.append((a,z*m))
        for a,v in sorted(selected):
            X.append(a);Y.append(v)
            prior.append(prior[-1]+v)
            processed+=abs(v)
        assert prior[-1]==orig[processed]
    assert processed==len(A) and X==sorted(set(X))
    assert sum(Y)==sum(u) and len(X)<=2*((n+b-1)//b+2)
    return X,Y,r,peak,cost

def form(n,A,u):
    pref=list(accumulate(u,initial=0))
    return pref[-1]**2+sum(z*(pref[bisect_right(A,2*n*n//a)]-
        pref[bisect_right(A,3*n*n//(2*a))]) for a,z in zip(A,u))

def lattice(n,A,u,N):
    M=sum(u)
    prev=F(M*M,3)
    d=3
    out=[]
    while d<=N:
        P=sum(z*w*fold(a+t,d,N) for a,z in zip(A,u) for t,w in zip(A,u))
        out.append(P-prev)
        prev=P
        d*=2
    return out

def audit(n):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in V]
    g=refresh(n,V,f)
    if n==900:
        q,J=assign(n,V,[f,g],16)
        tick=dict(zip(V,J))
    for mode,w in [('full',f),('refresh',g)]:
        A=[a for a,z in zip(V,w) if z]
        u=[z for z in w if z]
        b=isqrt(n)
        X,Y,r,peak,cost=compress(n,A,u,b)
        W=form(n,A,u)
        Q=form(n,X,Y)
        assert Q-W==r
        extra=['','','']
        if n==900:
            def terms(P,v):
                out=lattice(n,[tick[a] for a in P],v,6*q)
                assert sum(out)+F(4*sum(v)**2,3)==form(n,P,v)
                return out
            old=terms(A,u); new=terms(X,Y)
            extra=[':'.join(str(a)+'@'+str(v) for a,v in zip(X,Y)),':'.join(map(str,new)),
                sum(abs(a-bb) for a,bb in zip(old,new))]
        print(n,mode,b,len(A),len(X),sum(Y),sum(y*y for y in Y),W,Q,r,peak,cost,*extra,sep=',')

print('n,mode,b,sites,reps,M,weighted_diagonal,W,Q,error,peak_error,variation,representatives,periods_from_3,period_change_L1')
for n in (40,900,5000,10000,50000,200000,1000000): audit(n)
