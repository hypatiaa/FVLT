from fractions import Fraction as F
from math import isqrt
import numpy as np
print('X,mode,N,h,H,K,hits,coarse,topK,thresholdSum,excess,cut,paid,remainingThreshold,bound,peakCubeSqRatio,peakFourthRatio')
def test(h):
    X=h**3
    top=isqrt(3*X*X)
    pr=np.ones(top+1,dtype=bool)
    mu=np.ones(top+1,dtype=np.int8)
    for q in range(2,top+1):
        if pr[q]:
            pr[2*q::q]=False
            mu[q::q]*=-1
            if q*q<=top:mu[q*q::q*q]=0
    mu[::2]=0;mu[::3]=0
    g=mu[X+1:]
    N=len(g);H=1<<((h*h).bit_length()-1)
    K=(N+h*h-1)//(h*h)
    I=np.flatnonzero(g)
    for mode in ['actual','shuffle','cluster','teeth']:
        a=g.copy()
        if mode=='shuffle':a[I]=np.random.default_rng(X).permutation(g[I])
        if mode=='cluster':
            a[I]=np.where(np.arange(len(I))%2,1,-1)
            a[I[I<H]]=1
        if mode=='teeth':a[I]=1-2*((np.arange(len(I))//h)%2)
        S=np.r_[0,np.cumsum(a,dtype=np.int64)]
        visits=S[S%h==0]
        p=int(np.count_nonzero(np.diff(visits)))
        s=np.pad(S,(0,(-N)%H),mode='edge')
        C=int(abs(np.diff(s[::H])).sum())
        L=H
        B=Q=E=0;rows=[]
        R=U=F(0)
        while L>1:
            L//=2
            v=np.diff(s[::L])
            x,y=v[::2],v[1::2]
            d=(abs(x)+abs(y)-abs(x+y))//2
            assert np.array_equal(d,np.where(x*y<0,np.minimum(abs(x),abs(y)),0))
            r=np.sort(d)[::-1]
            b=int(r[:K].sum());B+=b
            q=int(r[K-1]) if K<=len(r) else 0
            cost=int(np.maximum(0,d-q).sum())
            assert b==K*q+cost
            Q+=q;E+=cost;rows.append((q,cost,int(d.sum())))
            assert len(r)*L**3<2**63
            R=max(R,F(int((d**3).sum())**2,N*N*L))
            U=max(U,F(sum(int(z)**4 for z in v if abs(z)>0),N*L*L))
        paid=E;rem=Q;cut=0
        for q,cost,total in rows:
            if 4*rem<=h:break
            cut+=1;rem-=q;paid+=total-cost
        assert 4*rem<=h
        bound=F(2*(C+2*paid),h)
        assert p<=bound
        print(X,mode,N,h,H,K,p,C,B,Q,E,cut,paid,rem,bound,R,U,sep=',')
for h in [16,32,64,100]:test(h)
