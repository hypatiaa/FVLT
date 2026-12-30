"""Exact successive passes. Run beside grid_check.py."""
from pathlib import Path
import sys
from math import isqrt
from bisect import bisect_right
from itertools import accumulate
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'grid_check.py').exists() else here.parent/'SmallGrid'))
from grid_check import sieve

def pref(w): return list(accumulate(w,initial=0))

def test(n):
    H=isqrt(3*n*n)
    mu=sieve(H)
    V=[x for x in range(n+1,H+1) if mu[x]]
    f=[mu[x] for x in V]
    D=len(f)
    N=n*n
    cuts=[(bisect_right(V,3*N//(2*a)),bisect_right(V,2*N//a)) for a in V]
    low=[i for i,x in enumerate(V) if 9*n<8*x and 3*x*x<4*N]
    high=[i for i,x in enumerate(V) if 3*n<2*x and 27*x*x<64*N]
    core=sorted(set(range(D))-set(low)-set(high))
    J=[i for i,a in enumerate(V) if 27*N<16*a*a and 3*a<4*n]
    assert set(J)<=set(core)
    def W(w):
        p=pref(w)
        return p[-1]**2+sum(x*(p[j]-p[i]) for x,(i,j) in zip(w,cuts))
    fixed=f.copy()
    for i in low+high: fixed[i]=0
    P=W(fixed)-sum(fixed)**2
    M=sum(f)
    A=sum(f[i] for i in low)
    def check(w):
        assert sum(w)==M and sum(w[i] for i in low)==A
        p,q=[pref(w[i] for i in group) for group in (low,high)]
        x=[4*V[i] for i in low]
        y=[3*V[i] for i in high]
        corr=sum(f[i]*(q[bisect_right(y,6*N//V[i])]-p[bisect_right(x,6*N//V[i])]) for i in core)
        G=W(w)
        assert 2*G==3*M*M-(M-2*A)**2+2*P+4*corr
        return G
    orig=check(f)
    events=sorted([(4*V[i],4,i) for i in low]+[(3*V[i],3,i) for i in high])
    def run(mode):
        w=f.copy()
        load=[0]*(D+1)
        steps=0
        def slots(sign):
            out=[]
            seen={}
            for t,k,i in events:
                if w[i]!=sign: continue
                seen[k]=i
                if len(seen)==2:
                    out.append((seen[4],seen[3]))
                    seen.clear()
            return out
        # Four fixed subwindows. Each pass takes two nonoverlapping slots.
        groups=[[i for t,k,i in events if k==b and f[i]==s and lo*n<100*t<hi*n]
                for b,s,lo,hi in [(4,1,451,452),(3,1,454,455),(4,-1,457,458),(3,-1,460,461)]]
        for depth in range(1,D+2):
            if mode=='stack':
                if not all(groups): break
                a,b,c,d=[group.pop() for group in groups]
                plus,minus=[(a,b)],[(c,d)]
            else:
                plus,minus=slots(1),slots(-1)
                if not plus or not minus: break
            for pos,neg in zip(plus,minus):
                # A pass has two separately disjoint lists, one per sign.
                steps+=1
                for sign,(i,j) in [(1,pos),(-1,neg)]:
                    assert w[i]==w[j]==sign and i!=j
                    w[i]=w[j]=0
                    x,y=sorted((4*V[i],3*V[j]))
                    load[bisect_right(V,6*N//y)]+=1
                    load[bisect_right(V,6*N//x)]-=1
        rounds=depth-1
        G=check(w)
        r=pref(x-y for x,y in zip(f,w))
        B=[r[j]-r[i] for i,j in cuts]
        T=pref(load)[1:-1]
        assert len(T)==D and all(abs(x)<=y for x,y in zip(B,T))
        assert sum(T)==sum(T[i] for i in J)
        assert orig-G==2*sum(f[i]*B[i] for i in J)
        assert abs(orig-G)<=2*sum(T)
        assert sum(map(abs,w))==D-4*steps>=len(core)
        print(n,mode,D,len(core),len(J),rounds,steps*4,max(T),sum(T),sum(b*b for b in B),orig,G,sep=',')
    run('short')
    run('stack')

if __name__=='__main__':
    print('n,mode,D,core,visible,passes,removed,peakLoad,totalLoad,energy,W,G')
    for n in [900,10000,50000,100000,200000,500000,1000000]: test(n)
