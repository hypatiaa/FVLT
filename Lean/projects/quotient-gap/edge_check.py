"""Run python -B edge_check.py beside cross_check.py. Integer tests except the phase diagnostic."""
from pathlib import Path
from math import gcd,isqrt
from bisect import bisect_right
from itertools import accumulate
from cmath import exp,pi
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'cross_check.py').exists() else here.parent/'CrossSquare'))
from cross_check import sieve,tick,phase

def pair(w,h):
    stack=[]
    pairs=[]
    rejected=0
    for i,x in enumerate(w):
        if not x: continue
        if stack and w[stack[-1]]==-x:
            pairs.append((stack.pop(),i))
        elif len(stack)<h: stack.append(i)
        else: rejected+=1
    assert rejected+len(stack)==sum(map(abs,w))-2*len(pairs)
    return pairs

def minimum(f,h):
    d={0:0}
    for x in f:
        nd={s:v+1 for s,v in d.items()}
        for s,v in d.items():
            if abs(s+x)<=h: nd[s+x]=min(nd.get(s+x,v),v)
        d=nd
    return d[0]

def pref(f): return list(accumulate(f,initial=0))

def test(n):
    H=isqrt(3*n*n)
    Q=max(4,1<<(H-n).bit_length())
    mu=sieve(H)
    V=[a for a in range(n+1,H+1) if mu[a]]
    idx={a:i for i,a in enumerate(V)}
    D=len(V)
    f=[mu[a] for a in V]
    F,_,_,_,L=phase(n,mu,H,Q)
    T=[tick(n,a,n) for a in V]
    u,v=tick(n,3,2),tick(n,2,1)
    cuts=[(bisect_right(T,u-t),bisect_right(T,v-t)) for t in T]
    X=[x for x in range(n//82+1,n//81+1) if mu[x] and gcd(x,6*5*7*13*17*19*23*97*127)==1]
    def seeds(xs): return [(idx[a*x],idx[b*x]) for x in xs for a,b in [(95,97),(119,127)]]
    def bounded(sign):
        out=[]
        s=0
        for x in X:
            if 0<=s+sign*mu[x]<=2:
                out.append(x)
                s+=sign*mu[x]
        return out
    chosen=max((bounded(1),bounded(-1)),key=len)
    seed=seeds(chosen)
    w=f.copy()
    for i,j in seed: w[i]=w[j]=0
    modes=[('columns',seeds(X)),('seeded',seed+pair(w,2))]
    for h in [1,4,16,D]:
        pairs=pair(f,h)
        if n<=10000 and h<D: assert minimum(f,h)==D-2*len(pairs)
        modes.append((str(h) if h<D else 'free',pairs))
    for mode,pairs in modes:
        g=f.copy()
        for i,j in pairs:
            assert i<j and g[i] and g[i]==-g[j]
            g[i]=g[j]=0
        m=sum(map(abs,g))
        P=pref(g)
        R=pref([x-y for x,y in zip(f,g)])
        assert R[-1]==0 and m==D-2*len(pairs)
        height=max(map(abs,R))
        if mode.isdigit(): assert height<=int(mode)
        if mode=='seeded': assert height<=4
        G=P[-1]**2+sum(x*(P[j]-P[i]) for x,(i,j) in zip(g,cuts))
        B=[R[j]-R[i] for i,j in cuts]
        E=sum(x*x for x in B)
        assert F-G==sum((x+y)*b for x,y,b in zip(f,g,B))
        assert abs(F-G)<=4*height*D and 2*abs(F-G)<=D+3*m+E
        if n==900:
            N=4*n
            for k in [0,1,11,N-1]:
                z=exp(2j*pi*k/N)
                A,C=[sum(x*z**t for x,t in zip(vec,T)) for vec in (f,g)]
                Y=sum(f[i]*sum(z**t for t in range(T[i],T[j])) for i,j in pairs)
                c=N*(k==0)+sum(z**(-j) for j in range(u+1,v+1))
                assert abs(c*(A*A-C*C)-(z**(-v)-z**(-u))*Y*(A+C))<1e-5
        print(n,D,len(X),len(chosen),mode,len(pairs),height,m,L,F,G,F-G,E,sep=',')

if __name__=='__main__':
    print('n,D,eligible,chosen,mode,pairs,height,remaining,L,F,G,delta,energy')
    for n in [900,10000,50000,100000,200000]: test(n)
