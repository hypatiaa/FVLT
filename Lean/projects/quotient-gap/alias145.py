"""Run beside omegaLocal.py. Integer checks only."""
from omegaLocal import levels
from bisect import bisect_right
from collections import defaultdict

def run(n,moduli):
    w=levels(n)
    V=sorted(w)
    s={a:(-1)**w[a] for a in V}
    def zone(a):return int(2*a*a>3*n*n)+int(a*a>2*n*n)
    def W(g):
        F=[0]
        for a in V:F.append(F[-1]+g[a])
        return F[-1]**2+sum(g[a]*(F[bisect_right(V,2*n*n//a)]-
            F[bisect_right(V,3*n*n//(2*a))]) for a in V)
    for q in moduli:
        def read(g):
            t=defaultdict(int)
            for a in V:t[zone(a),a%q]+=g[a]
            return t
        def pairs(lo,hi,u,v,sign=1):
            A,B=defaultdict(list),defaultdict(list)
            for a in V:
                if lo*n<100*a<=hi*n and s[a]==sign:A[a%q].append(a)
                if u*n<100*a<=v*n and s[a]==-sign:B[a%q].append(a)
            return [(a,b) for r in A for a,b in zip(A[r],B[r])]
        L=pairs(101,105,114,118)
        for sign in (1,-1):
            M=pairs(123,126,135,139,sign)
            assert len({a for p in L+M for a in p})==2*(len(L)+len(M))
            base=read(s)
            out=[]
            for ps in ([],L,M,L+M):
                t=s.copy()
                for a,b in ps:
                    assert s[a]==-s[b] and a%q==b%q and zone(a)==zone(b)
                    t[a],t[b]=t[b],t[a]
                assert read(t)==base
                out.append(W(t))
            z,p,r,both=out
            assert both-p-r+z==sign*8*len(L)*len(M)
            print(n,q,sign,len(L),len(M),*out,both-p-r+z,flush=True)
for n in (5000,100000,1000000):run(n,[6,96,768] if n<1000000 else [96])
