"""Integer controls, run beside omegaLocal.py."""
from omegaLocal import levels
from collections import defaultdict
from bisect import bisect_right

def run(n,q):
    w=levels(n)
    s={a:(-1)**w[a] for a in w}
    V=sorted(s)
    def zone(a):return int(2*a*a>3*n*n)+int(a*a>2*n*n)
    def W(g):
        F=[0]
        for a in V:F.append(F[-1]+g[a])
        return F[-1]**2+sum(g[a]*(F[bisect_right(V,2*n*n//a)]-
            F[bisect_right(V,3*n*n//(2*a))]) for a in V)
    def cubes(lo,hi,dh,sign):
        used=set()
        out=[]
        steps=range((40*n//(1000*q)+1)*q,dh*n//1000+1,q)
        for a in V:
            if not lo*n<100*a<=hi*n or s[a]!=-sign or a in used:continue
            B=[b for b in steps if s.get(a-b)==sign and a-b not in used]
            for j,h in enumerate(B):
                k=next((k for k in B[j+1:] if s.get(a-h-k)==-sign and a-h-k not in used),None)
                if k:
                    c=(a,a-h,a-k,a-h-k)
                    assert len({zone(t) for t in c})==1
                    used.update(c)
                    out.append(c)
                    break
        return out
    def read(g):
        m=defaultdict(int)
        for a in V:
            for j in (0,1):m[zone(a),a%q,j]+=g[a]*a**j
        return m
    L=cubes(115,116,65,1)
    base=read(s)
    for sign in (1,-1):
        M=cubes(132,133,47,sign)
        out=[]
        for groups in ([],L,M,L+M):
            T={i for c in groups for i in c}
            assert len(T)==4*len(groups)
            g=s.copy()
            for i in T:g[i]*=-1
            assert read(g)==base
            out.append(W(g))
        z,p,r,b=out
        assert b-p-r+z==8*sign*len(L)*len(M)
        print(n,q,sign,len(L),len(M),*out,b-p-r+z,flush=True)
for n in (10000,100000,1000000):run(n,96)
