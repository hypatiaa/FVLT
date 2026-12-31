"""Exact finite stress test. Only mask zero uses the original Mobius signs."""
from math import isqrt,gcd
from bisect import bisect_right
from itertools import accumulate

def run(n):
    m=isqrt(3*n*n)
    mu=[1]*(m+1)
    seen=bytearray(m+1)
    for p in range(2,m+1):
        if seen[p]:continue
        for i in range(p,m+1,p):
            seen[i]=1
            mu[i]*=-1
        for i in range(p*p,m+1,p*p):mu[i]=0
    V=[i for i in range(n+1,m+1) if mu[i] and gcd(i,6)==1]
    from fractions import Fraction as F
    def W(S):
        P=list(accumulate(S,initial=0))
        return P[-1]**2+sum(s*(P[bisect_right(V,2*n*n//a)]-P[bisect_right(V,3*n*n//(2*a))]) for a,s in zip(V,S))
    print(n,len(V))
    for M in [2,4,8]:
        h=F(n,100*M)
        cuts=set()
        for j in range(M//2):
            a=round(F(6*n,5)+(4*j+1)*h)
            cuts.update([2*n*n//a,3*n*n//(2*a)])
        assert len(cuts)==M
        def bundle(x):
            u=set()
            for r in range(24):
                def pick(l,b,s):
                    return [v for v in V[bisect_right(V,x+l*h/100):bisect_right(V,x+b*h/100)] if v%24==r and mu[v]==s]
                a,b=pick(5,20,1),pick(-48,-32,-1)
                k=min(len(a),len(b))
                u.update(a[:k]+b[:k])
            return u
        D,E=set(),set()
        pairs=[]
        for i in range(2*M):
            x=F(6*n,5)+(2*i+1)*h
            y=2*n*n/x
            if any(abs(z-c)<=h/2 for z in (x,y) for c in cuts):continue
            d,e=bundle(x),bundle(y)
            assert d and e and not d&e and not (D|E)&(d|e)
            D.update(d)
            E.update(e)
            pairs.append((len(d)//2,len(e)//2))
            if len(pairs)==M:break
        assert len(pairs)==M
        out=[]
        for A in [set(),D,E,D|E]:
            for c in cuts|{m}:
                for q in [6,12,24]:
                    delta=[0]*q
                    for v in A:
                        if v<=c:delta[v%q]+=mu[v]
                    assert not any(delta)
            out.append(W([-mu[v] if v in A else mu[v] for v in V]))
        gap=out[3]-out[1]-out[2]+out[0]
        assert gap==-8*sum(k*l for k,l in pairs)
        print(M,sorted(cuts),pairs,out,gap)
run(1000000)
