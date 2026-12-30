"""Prime threshold and adaptive conductor budget. Sieve and balanced assignment as in GainBand."""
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

def check(n):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in V]
    g=refresh(n,V,f)
    H=1<<((n.bit_length()-1)//2)
    q,J=assign(n,V,[f,g],H)
    N=6*q
    assert N>=2*n
    groups=[]
    seen=set()
    address={a:i for i,a in enumerate(V)}
    for p in range(isqrt(2*n)+1,n+1):
        if p<5 or any(p%j==0 for j in range(2,isqrt(p)+1)): continue
        indices=[address[a] for a in range((n//p+1)*p,len(mu),p) if a in address]
        assert not seen.intersection(indices)
        seen.update(indices)
        if indices: groups.append((p,indices))
    for mode,u in [('full',f),('refresh',g)]:
        L=n.bit_length()-1
        pairs=tailpairs=tailcount=active=tailactive=0
        child=paid=cost=oldcost=tail=tailcost=added=totalcost=0
        for p,I in groups:
            A=[i for i in I if u[i]]
            s=len(A)
            if not s: continue
            active+=s
            pairs+=s*s
            large=p*L>=n
            M=sum(u[i] for i in A)
            prev=F(M*M,3)
            total=F(4*M*M,3)
            if large:
                tailpairs+=s*s
                tailcount+=1
                tailactive+=s
                paid+=total
                cost+=total
                tailcost+=total
            d=3
            ticks=[(J[i]+J[j],u[i]*u[j]) for i in A for j in A]
            while d<=N:
                # Twice the lift count at distance k.
                r=N//d
                v=0
                for t,w in ticks:
                    k=min(t%d,(-t)%d)
                    b=2*(3*k<d)+(3*k==d)
                    z=(2*(6*k<d)+(6*k==d)) if r==1 else (2*(r//3)+b if r%6==2 else 2*(r//3+1)-b)
                    v+=w*z
                P=F(v,2*r)
                c=P-prev
                total+=c
                assert abs(c)<=F(d*s*s,N*(1 if d==3 else 2))
                totalcost+=abs(c)
                if large: tailcost+=abs(c)
                if d*s<=N: oldcost+=abs(c)
                if d*s<=N or d*n*n<=N*(p*L)**2:
                    paid+=c
                    cost+=abs(c)
                    if d*s>N: added+=abs(c)
                prev=P
                d*=2
            actual=sum(u[i]*u[j]*(1+int(3*n*n<2*V[i]*V[j]<=4*n*n)) for i in A for j in A)
            assert total==actual
            child+=actual
            if large: tail+=actual
        assert oldcost<=active and tailcost<=F(7*tailpairs,3)
        assert cost>=oldcost+added and totalcost<=pairs
        pref=list(accumulate(u,initial=0))
        W=pref[-1]**2+sum(w*(pref[bisect_right(V,2*n*n//a)]-
            pref[bisect_right(V,3*n*n//(2*a))]) for a,w in zip(V,u))
        print(n,mode,N,L,active,pairs,totalcost,tailcount,tailactive,tailpairs,tail,tailcost,
              oldcost,added,paid,cost,child-paid,W-child,W-paid,W,sep=',')

print('n,mode,N,L,labelled,ordered,nonconstant_abs,tail_blocks,tail_sites,tail_pairs,tail_W,tail_abs,old_abs,new_nonconstant_abs,covered,covered_abs,inner_remaining,outside,remaining,W')
for n in (40,900,5000,10000,50000): check(n)
