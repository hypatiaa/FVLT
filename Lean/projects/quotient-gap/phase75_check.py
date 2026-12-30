"""Twisted doubling, certified fixed-point intervals. Uses GainBand clock for comparison."""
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





scale=1<<96
def logbox(a,b):
    # 2 atanh((a-b)/(a+b)). 60 terms, remainder < one grid unit.
    x,y=a-b,a+b
    assert abs(2*x)<=y
    z=sum((2*scale*x**k)//(k*y**k) for k in range(1,120,2))
    return z-1,z+61

def site(a,n):
    lo,hi=logbox(a**4,3*n**4)
    u,v=logbox(16,9)
    return min(lo*scale//u,lo*scale//v),max(hi*scale//u,hi*scale//v)+1

def audit(n,mode):
    mu=sieve(isqrt(3*n*n))
    A=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in A]
    g=refresh(n,A,f)
    q,J=assign(n,A,[f,g],1<<((n.bit_length()-1)//2))
    V=[(a,j,w,site(a,n)) for a,j,w in zip(A,J,f if mode=='full' else g) if w]
    M=sum(w for _,_,w,_ in V)**2
    D=len(V)
    levels=max(0,((D*D+n-1)//n-1).bit_length())
    assert q%2**levels==0
    res=[0]*levels
    alt=[0]*levels
    P=W=0
    for i,(a,x,s,(l,h)) in enumerate(V):
        for b,y,t,(v,w) in V[:i+1]:
            weight=s*t*(1+(b!=a))
            W+=weight*(1+(3*n*n<2*a*b<=4*n*n))
            L,U=l+v,h+w
            r=x+y
            for j in range(levels+1):
                k=L//scale
                assert k==U//scale
                inside=k%6 in (0,5)
                if not j:assert inside==(3*n*n<2*a*b<=4*n*n)
                if j==levels:
                    P+=weight*inside
                    break
                digit=int(inside)-int(k%6 in (2,3))
                res[j]+=weight*digit
                alt[j]+=weight*(int(abs((r+3*q)%(6*q)-3*q)<q)*2+int(abs((r+3*q)%(6*q)-3*q)==q)-int(abs(r%(6*q)-3*q)<q)*2-int(abs(r%(6*q)-3*q)==q))
                L,U=2*L+3*scale,2*U+3*scale
                r=2*r+3*q
    C=[F((-1)**j*u,2**(j+1)) for j,u in enumerate(res)]
    B=[F((-1)**j*u,2**(j+2)) for j,u in enumerate(alt)]
    assert C[:1]==B[:1]
    R=F((-1)**levels,2**levels)*(P-F(M,3))
    assert W==F(4*M,3)+sum(C)+R and abs(R)<=F(2*n,3)
    print(n,mode,D,levels,W,F(4*M,3),sum(C),R,' '.join(map(str,C)),' '.join(map(str,B)),sep=',')

print('n,mode,D,depth,W,constant,physical_sum,tail,physical_digits,balanced_clock_digits')
for n in (40,100,400,900,2000,5000):
    for mode in ('full','refresh'):audit(n,mode)
