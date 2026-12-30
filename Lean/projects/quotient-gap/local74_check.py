"""Local matching tournament. Fixed clock from MatchingArc. Exact rational audit."""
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




from collections import Counter
from functools import lru_cache
def audit(n,mode,positive=False):
    mu=sieve(isqrt(3*n*n))
    A=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in A]
    g=refresh(n,A,f)
    q,J=assign(n,A,[f,g],1<<((n.bit_length()-1)//2))
    V=[(a,j,z) for a,j,z in zip(A,J,f if mode=='full' else g) if z]
    if len(V)%2: V.append((0,0,0))
    if positive: V=[(a,j,abs(z)) for a,j,z in V]
    D=len(V)
    N=6*q
    def edge(i,j): return min(i,j),max(i,j)
    def score(e):
        a,_,s=V[e[0]]; b,_,t=V[e[1]]
        return s*t*(1+int(3*n*n<2*a*b<=4*n*n))
    @lru_cache(None)
    def bands(e):
        _,i,s=V[e[0]]; _,j,t=V[e[1]]
        prev=F(1,3); d=3; out=[4*prev*s*t]
        while d<=N:
            P=fold(i+j,d,N)
            out.append((P-prev)*s*t)
            prev=P
            d*=2
        assert sum(out)==score(e) and sum(map(abs,out[1:]))<=1
        return out
    def valid(E): return sorted(t for e in E for t in e)==list(range(D))

    def initial(i):
        p=[0]*D
        for a in range(D-1):p[a]=(2*i-a)%(D-1)
        p[i]=D-1; p[-1]=i
        return p,1,F(0)
    def E(p):return [(i,j) for i,j in enumerate(p) if i<j]
    def combine(A,B,level):
        x,h,r=A; y,k,t=B
        p=x.copy()
        moves=[]
        diffs=[0]
        for a,b in E(y):
            c,d=p[a],p[b]
            if c==b:continue
            jump=score((a,b))+score((c,d))-score((a,c))-score((b,d))
            assert abs(jump)<=8
            moves.append((a,b,c,d))
            p[a],p[b],p[c],p[d]=b,a,d,c
            diffs.append(diffs[-1]+jump)
        assert p==y
        target=(k*diffs[-1]-h*r-k*t)/(h+k)
        i=min(range(len(diffs)),key=lambda i:abs(diffs[i]*target.denominator-target.numerator))
        p=x.copy()
        for a,b,c,d in moves[:i]:p[a],p[b],p[c],p[d]=b,a,d,c
        err=diffs[i]-target
        assert abs(err)<=4 and valid(E(p))
        return p,h+k,F(int(err*(1<<level)),1<<level)
    def choose(i,j):
        if j-i==1:return initial(i)
        m=(i+j)//2
        return combine(choose(i,m),choose(m,j),(j-i-1).bit_length())
    p,h,r=choose(0,D-1)
    # Only now measure the full population and its mean.
    S=sum(map(score,E(p)))
    diag=sum(score((i,i)) for i in range(D))
    W=diag+2*sum(score((i,j)) for i in range(D) for j in range(i))
    mean=F(W-diag,2*h)
    assert h==D-1 and abs(S-mean-r)<1 and abs(S-mean)<5
    mass=sum(z for _,_,z in V)
    # Ordered cyclic convolution by exact integer polynomial multiplication.
    width=(D*D).bit_length()+1
    def poly(sign):return sum(1<<(width*(j%N)) for _,j,z in V if z==sign)
    u,v=poly(1),poly(-1)
    mask=(1<<width)-1
    def coeff(w):
        data=w.to_bytes((2*N*width+7)//8,'little')
        def digit(i):
            off=i*width
            return (int.from_bytes(data[off//8:(off+width+7)//8],'little')>>(off%8))&mask
        return [digit(i)+digit(i+N) for i in range(N)]
    H=[a-b for a,b in zip(coeff(u*u+v*v),coeff(2*u*v))]
    assert sum(H)==mass**2
    base=F(4*mass**2,3)
    d=3; prev=F(mass**2,3); variation=0
    while d<=N:
        P=sum(sum(H[i::d])*fold(i,d,N) for i in range(d))
        variation+=abs(P-prev)
        prev=P; d*=2
    assert prev+mass**2==W
    print(n,'positive' if positive else mode,D,diag,W,base,W-base,variation,mean,S,r,sep=',')

print('n,mode,D_even,diag,W,constant,higher_signed,higher_l1,mean,selected,carry')
for n in (40,100,400,900,2000,5000):
    for mode in ('full','refresh'):audit(n,mode)
    if n in (900,5000):audit(n,'refresh',True)
