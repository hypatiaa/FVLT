"""Exact sharp product cuts. Run beside edge_check.py, cross_check.py and grid_check.py."""
from pathlib import Path
import sys
from math import isqrt
from bisect import bisect_right
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'edge_check.py').exists() else here.parent/'EdgeFilter'))
from edge_check import pair,pref,sieve

def test(n):
    H=isqrt(3*n*n)
    mu=sieve(H)
    V=[a for a in range(n+1,H+1) if mu[a]]
    f=[mu[a] for a in V]
    D=len(V)
    Q=max(4,1<<(H-n).bit_length())
    cuts=[(bisect_right(V,3*n*n//(2*a)),bisect_right(V,2*n*n//a)) for a in V]
    def form(w):
        p=pref(w)
        return p[-1]**2+sum(x*(p[j]-p[i]) for x,(i,j) in zip(w,cuts))
    W=form(f)
    L=W
    for a in V:
        L-=1+(3*n*n<2*a*a<=4*n*n)
        b=((a+n)//Q+1)*Q-a
        if b<=H and a!=b:
            L-=mu[a]*mu[b]*(1+(3*n*n<2*a*b<=4*n*n))
    def slots(sign):
        events=sorted((k*a,k,i) for i,a in enumerate(V) for k in (3,4)
            if 9*n<2*k*a and 3*(k*a)**2<64*n*n and f[i]==sign
            and (25*k*a<114*n if sign==1 else 25*k*a>114*n))
        seen={}
        out=[]
        for t,k,i in events:
            seen[k]=i
            if len(seen)==2:
                out.append((seen[4],seen[3]))
                seen.clear()
        return out
    up,down=slots(1),slots(-1)
    h=min(len(up),len(down))
    sync=[(i,j) for p,q in zip(up,down) for i,j in zip(p,q)]
    rest=f.copy()
    for i,j in sync: rest[i]=rest[j]=0
    modes=[('twin',sync),('lowOnly',[(p[0],q[0]) for p,q in zip(up,down)]),
           ('plus4',sync+pair(rest,4)),('cap4',pair(f,4)),
           ('grow',pair(f,isqrt(isqrt(n)))),('equalCap',pair(f,h))]
    for mode,pairs in modes:
        g=f.copy()
        for i,j in pairs:
            assert i<j and g[i] and g[i]==-g[j]
            g[i]=g[j]=0
        R=pref([x-y for x,y in zip(f,g)])
        height=max(map(abs,R))
        B=[R[j]-R[i] for i,j in cuts]
        E=sum(x*x for x in B)
        G=form(g)
        assert R[-1]==0 and W-G==sum((x+y)*b for x,y,b in zip(f,g,B))
        assert abs(L-W)<=4*D
        if mode=='twin':
            assert height==h and E<=D and max(map(abs,B))<=1 and abs(L-G)<=6*D
        if mode=='lowOnly': assert height==h
        if mode=='plus4':
            assert abs(height-h)<=4 and E<=81*D and abs(L-G)<=22*D
        print(n,D,mode,len(pairs),height,max(map(abs,B)),E,L,W,G,sep=',')

if __name__=='__main__':
    print('n,D,mode,pairs,height,peak,energy,L,W,G')
    for n in [900,10000,50000,100000,200000,500000,1000000]: test(n)
