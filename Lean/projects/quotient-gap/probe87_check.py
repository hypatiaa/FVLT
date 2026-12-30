"""Run python probe87_check.py with the adjacent grid_check.py."""
from pathlib import Path

from math import isqrt,gcd
from bisect import bisect_left,bisect_right
from itertools import accumulate
import sys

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

def audit(n):
    mu=sieve(isqrt(3*n*n))
    V=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[int(mu[a]) for a in V]
    X,Y=9*n//8,4*n//3
    h=min(n//50,isqrt(n)*n.bit_length())
    m=h//24
    boxes=[(x+i*h,x+(i+1)*h) for x in [X,Y] for i in [-4,1]]
    assert all(b<c for (_,b),(c,_) in zip(boxes,boxes[1:]))
    for i,(a,b) in enumerate(boxes):
        for j,(c,d) in enumerate(boxes):
            if (i>=2 and j>=2) or {i,j}=={1,3}:
                assert 3*n*n<2*a*c<=2*b*d<=4*n*n
            else:
                assert 2*b*d<=3*n*n
    I=[range(bisect_right(V,a),bisect_right(V,b)) for a,b in boxes]
    a,b,c,d=[sum(f[i] for i in r) for r in I]
    ranges=[(bisect_right(V,3*n*n//(2*v)),bisect_right(V,2*n*n//v)) for v in V]
    def form(u,w):
        P=list(accumulate(w,initial=0))
        return sum(u)*P[-1]+sum(x*(P[r]-P[l]) for x,(l,r) in zip(u,ranges))
    def score(u):
        pairs=[]
        g=refresh(n,V,u,pairs)
        assert sorted(i for j,k,_ in pairs for i in (j,k))==[i for i,x in enumerate(g) if not x]
        assert sum(g)==sum(u)
        w,z=form(u,u),form(g,g)
        assert abs(w-z)<=32*n*n.bit_length()
        return w,z
    W,G=score(f)
    raw=[]; post=[]; mixed=[]
    for s,t in [(1,1),(1,-1),(-1,1),(-1,-1)]:
        u=f.copy()
        for r,q in zip(I,[s,-s,t,-t]):
            ids=[i for i in r if V[i]%6==1 and f[i]==q][:m]
            assert len(ids)==m
            for i in ids: u[i]*=-1
        delta=[x-y for x,y in zip(u,f)]
        assert sum(delta)==0 and sum(map(abs,delta))==8*m
        w,z=score(u)
        linear=2*form(delta,f)
        assert w==W+linear+8*m*m*s*t
        raw.append(w);post.append(z);mixed.append(abs(linear))
    assert raw[0]-raw[1]-raw[2]+raw[3]==32*m*m
    print(n,h,m,W,G,(a+b)*(c+d)+b*d,max(mixed),*raw,*post,sep=',')
if __name__=='__main__':
    print('n,h,m,W,G,tile,max_abs_linear,Wpp,Wpm,Wmp,Wmm,Gpp,Gpm,Gmp,Gmm')
    for n in (12000,48000,120000,240000): audit(n)
