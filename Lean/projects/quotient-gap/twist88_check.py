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
    X,Y=27*n//20,40*n//27
    h=min(n//75,isqrt(n)*n.bit_length()**2)
    prime=bytearray([1])*len(mu)
    prime[:2]=bytes(2)
    for p in range(2,isqrt(len(mu))+1):
        if prime[p]:
            for j in range(p*p,len(mu),p): prime[j]=0
    boxes=[(x+i*h,x+(i+1)*h) for x in [X,Y] for i in [-2,3]]
    assert all(b<c for (_,b),(c,_) in zip(boxes,boxes[1:]))
    for i,(a,b) in enumerate(boxes):
        for j,(c,d) in enumerate(boxes):
            if (i<2 and j<2) or {i,j}=={0,2}:
                assert 3*n*n<2*a*c<=2*b*d<=4*n*n
            else:
                assert 2*a*c>4*n*n
    I=[range(bisect_right(V,a),bisect_right(V,b)) for a,b in boxes]
    def factor(v):
        if prime[v]: return v
        if v%5==0 and prime[v//5]: return v//5
        return 0
    pools={(j,q):[i for i in r if V[i]%6==1 and f[i]==q and factor(V[i])]
           for j,r in enumerate(I) for q in (-1,1)}
    m=min(map(len,pools.values()))
    assert m>0
    core=[len(pools[j,1])-len(pools[j,-1]) for j in range(4)]
    def tile(u,v):
        return sum(u)*sum(v)+u[0]*v[0]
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
        twists=set()
        for j,q in enumerate([s,-s,t,-t]):
            ids=pools[j,q][:m]
            assert len(ids)==m
            for i in ids: u[i]*=-1
            twists.update(factor(V[i]) for i in ids)
        assert len(twists)==4*m
        sign=[1]*len(mu)
        for p in twists:
            for v in range(p,len(mu),p): sign[v]*=-1
        assert u==[mu[v]*sign[v] for v in V]
        delta=[x-y for x,y in zip(u,f)]
        assert sum(delta)==0 and sum(map(abs,delta))==8*m
        w,z=score(u)
        linear=2*form(delta,f)
        assert w==W+linear+8*m*m*s*t
        raw.append(w);post.append(z);mixed.append(abs(linear))
    assert raw[0]-raw[1]-raw[2]+raw[3]==32*m*m
    A,B=core[:2],core[2:]
    R,S=[a-A[0],b-A[1]],[c-B[0],d-B[1]]
    parts=tile(A,B),tile(A,S)+tile(R,B),tile(R,S)
    assert sum(parts)==(a+b)*(c+d)+a*c
    print(n,h,m,W,G,*core,*parts,sum(parts),max(mixed),*raw,*post,sep=',')
if __name__=='__main__':
    print('n,h,m,W,G,Am,Ap,Bm,Bp,core,mixed,rest,tile,max_abs_linear,Wpp,Wpm,Wmp,Wmm,Gpp,Gpm,Gmp,Gmm')
    for n in (54000,108000,216000,432000): audit(n)
