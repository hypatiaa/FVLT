"""Exact cube comparisons. Run beside grid_check.py."""
from pathlib import Path
from math import isqrt
from itertools import accumulate
from bisect import bisect_right
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'grid_check.py').exists() else here.parent/'SmallGrid'))
from grid_check import sieve

def test(n):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in V]
    D=len(V)
    N=n*n
    cuts=[(bisect_right(V,3*N//(2*a)),bisect_right(V,2*N//a)) for a in V]
    core=[i for i,a in enumerate(V) if not (9*n<8*a and 3*a*a<4*N or 3*n<2*a and 27*a*a<64*N)]
    def form(w):
        p=list(accumulate(w,initial=0))
        return p[-1]**2+sum(x*(p[j]-p[i]) for x,(i,j) in zip(w,cuts))
    W=form(f)
    def below(b,j):
        return bisect_right(cubes,b**3*4**j//3**j)
    cubes=[a**3 for a in V]
    for H in (32,128,512,2048):
        g=f.copy()
        local=f.copy()
        counts=[0,0,0]
        def six(b): return b**6*4**10<=27*n**6*3**10
        for b in range(n,n+n//8,H):
            if 3*(b+H)**3>4*n**3: break
            if six(b)!=six(b+H): continue
            layers=6 if six(b) else 5
            cells=[]
            for j in range(layers):
                left,right=below(b,j),below(b+H,j)
                pos,neg=[],[]
                for i in range(left,right):
                    (pos if f[i]>0 else neg).append(i)
                cells.append((pos,neg))
                for i,k in zip(pos,neg):
                    assert local[i]==1 and local[k]==-1
                    local[i]=local[k]=0
            def take(j,k,z):
                step=abs(j-k)
                assert step in (1,2)
                counts[step]+=z
                for _ in range(z):
                    for u in (j,k):
                        i=cells[u][0].pop()
                        l=cells[u][1].pop()
                        assert g[i]==1 and g[l]==-1
                        g[i]=g[l]=0
            def cap(j): return min(map(len,cells[j]))
            for order in ([(0,1,2),(3,4,5)] if layers==6 else [(0,1,3,4,2)]):
                m=len(order)
                c=list(map(cap,order))
                z=[sum((-1)**d*c[(i-d)%m] for d in range(m)) for i in range(m)]
                # z[i] is twice the load of the edge i -> i+1
                assert all(z[i-1]+z[i]==2*c[i] for i in range(m))
                if min(z)>=0:
                    for i,j in enumerate(order): take(j,order[(i+1)%m],z[i]//2)
                else:
                    counts[0]+=1
                    for i,j in enumerate(order):
                        k=order[(i+1)%m]
                        take(j,k,min(cap(j),cap(k)))
        assert D-sum(map(abs,g))==4*sum(counts[1:])
        for name,w in [('ratio',g),('local',local)]:
            R=list(accumulate((x-y for x,y in zip(f,w)),initial=0))
            h=max(map(abs,R))
            B=[R[j]-R[i] for i,j in cuts]
            G=form(w)
            assert R[-1]==0 and h<=H and abs(W-G)<=4*H*D
            assert W-G==sum((x+y)*b for x,y,b in zip(f,w,B))
            print(n,H,name,D,sum(map(abs,w)),len(core),sum(w[i]==0 for i in core),
                  *(counts if name=='ratio' else [0]*3),h,sum(x*x for x in B),W,G,sep=',')

if __name__=='__main__':
    print('n,H,method,D,remaining,oldCore,reachedCore,fallback,links1,links2,height,energy,W,G')
    for n in (900,10000,100000,200000,500000,1000000): test(n)
