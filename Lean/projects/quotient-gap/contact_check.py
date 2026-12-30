"""Recompute sharp forms from one persistent population per policy. Run beside grid_check.py."""
from pathlib import Path
import sys
from math import isqrt
from itertools import accumulate
from bisect import bisect_right,bisect_left
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'grid_check.py').exists() else here.parent/'SmallGrid'))
from grid_check import sieve

def ratio2048(n,V,f):
    D=len(V)
    def below(b,j):
        return bisect_right(cubes,b**3*4**j//3**j)
    cubes=[a**3 for a in V]
    for H in (2048,):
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
    return g

def test(n,prior):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in V]
    if prior:
        g=ratio2048(n,V,f)
        V=[a for a,x in zip(V,g) if x]
        f=[x for x in g if x]
    D=len(V)
    dist=[min(a-V[i-1] if i else n,V[i+1]-a if i+1<D else n) for i,a in enumerate(V)]
    assert sum(dist)<=2*n
    cuts=[(bisect_right(V,3*n*n//(2*a)),bisect_right(V,2*n*n//a)) for a in V]
    def form(w):
        p=list(accumulate(w,initial=0))
        return p[-1]**2+sum(x*(p[j]-p[i]) for x,(i,j) in zip(w,cuts))
    W=form(f)
    H=isqrt(isqrt(n-1))+1
    tail=[x if d>H else 0 for x,d in zip(f,dist)]
    tailW=form(tail)
    otherW=form([x-y for x,y in zip(f,tail)])
    cross=W-tailW-otherW
    for mode in ('both','one','refresh','complete'):
        w=f.copy()
        used=set()
        marks=[0]*(n+1)
        length=0
        def remove(i,j):
            nonlocal length
            assert i not in used and j not in used and i!=j and w[i] and w[i]==-w[j]
            used.update((i,j))
            w[i]=w[j]=0
            a,b=sorted((V[i],V[j]))
            marks[a-n]+=1
            marks[b-n]-=1
            length+=b-a
        epochs=0
        while True:
            active=[i for i,x in enumerate(w) if x]
            if len(active)<2: break
            gap={i:min(V[i]-V[active[j-1]] if j else n,
                       V[active[j+1]]-V[i] if j+1<len(active) else n)
                 for j,i in enumerate(active)}
            before=len(used)
            h=1
            while h<max(gap.values()):
                for i,d in gap.items():
                    if not w[i] or not h<d<=2*h: continue
                    a=V[i]
                    choices=(j for j in range(bisect_left(V,a-2*h),bisect_right(V,a+2*h))
                             if w[j]==-w[i] and (mode!='both' or h<gap[j]<=2*h))
                    j=min(choices,key=lambda k:(abs(V[k]-a),k),default=None)
                    if j is not None: remove(i,j)
                h*=2
            if len(used)==before: break
            epochs+=1
            if mode!='refresh': break
        if mode=='complete':
            for i,j in zip([i for i,x in enumerate(w) if x>0],[i for i,x in enumerate(w) if x<0]):
                remove(i,j)
        G=form(w)
        R=list(accumulate((x-y for x,y in zip(f,w)),initial=0))
        B=[R[j]-R[i] for i,j in cuts]
        E=sum(x*x for x in B)
        S=sum(x*x for x in accumulate(marks))
        m=sum(map(abs,w))
        assert R[-1]==0 and len(used)+m==D and W-G==sum((x+y)*b for x,y,b in zip(f,w,B))
        if mode=='complete': assert m==abs(sum(f)) and m*m<=G<=2*m*m
        else:
            assert length<=4*n*epochs and S<=16*length*epochs and E<=8*S and abs(W-G)<=8*length
        print(n,prior,D,mode,epochs,H,sum(map(abs,tail)),tailW,cross,len(used)//2,m,length,S,E,sum(f),W,G,sep=',')

if __name__=='__main__':
    print('n,prior,D,mode,epochs,H,isolated,isolatedW,mixed,pairs,remaining,span,depth2,energy,total,W,G')
    for n in (900,10000,50000,100000,200000,500000,1000000):
        test(n,0)
        if n>=100000: test(n,2048)
