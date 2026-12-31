"""Integer controls, run beside omegaLocal.py."""
from omegaLocal import levels
from collections import defaultdict
from math import isqrt
from bisect import bisect_right

def run(n,q,small=False):
    unit=1300 if small else 1000
    w=levels(n)
    s={a:(-1)**w[a] for a in w}
    V=sorted(s)
    def zone(a):return int(2*a*a>3*n*n)+int(a*a>2*n*n)
    def W(g):
        F=[0]
        for a in V:F.append(F[-1]+g[a])
        return F[-1]**2+sum(g[a]*(F[bisect_right(V,2*n*n//a)]-
            F[bisect_right(V,3*n*n//(2*a))]) for a in V)
    def tag(a):
        if w.get(a)==1:return -1
        if w.get(a)==2 and a%7==0:return 1
        return 0
    def cubes(lo,hi,dh,sign):
        used=set()
        out=[]
        steps=range(((6 if small else 10)*n//(unit*q)+1)*q,dh*n//unit+1,q)
        for a in V:
            if not lo*n<unit*a<=hi*n or tag(a)!=-sign or a in used:continue
            B=[b for b in steps if tag(a-b)==sign and a-b not in used]
            for j,h in enumerate(B):
                k=next((k for k in B[j+1:] if tag(a-h-k)==-sign and a-h-k not in used),None)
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
    L=cubes(1501,1502,8,1) if small else cubes(1156,1158,22,1)
    base=read(s)
    def shadow(C):
        T=sorted(a for c in C for a in c)
        F=[0]
        for a in T:F.append(F[-1]-2*s[a])
        assert F[-1]==0
        return lambda b:F[bisect_right(T,2*n*n//b)]-F[bisect_right(T,3*n*n//(2*b))]
    H=isqrt(3*n*n)
    boxes=((1485,1502),(1675,1692)) if small else ((1112,1158),(1231,1303))
    safe=[b for b in range(n+1,H+1) if all(
        hi*b<=(3*unit//2)*n or lo*b>=(2*unit)*n or (lo*b>=(3*unit//2)*n and hi*b<=(2*unit)*n)
        for lo,hi in boxes)]
    f=shadow(L)
    for sign in (1,-1):
        M=cubes(1691,1692,8,sign) if small else cubes(1301,1303,35,sign)
        m=shadow(M)
        assert all(f(b)==m(b)==0 for b in safe)
        same=sum(f(b)==m(b)==0 for b in range(n+1,H+1))
        out=[]
        for groups in ([],L,M,L+M):
            T={i for c in groups for i in c}
            assert len(T)==4*len(groups)
            P={t if tag(t)==-1 else t//7 for t in T}
            assert len(P)==len(T)
            touched=set()
            for p in P:
                assert 7*p>n
                for a in range(p,V[-1]+1,p):
                    if a in w:
                        assert a not in touched
                        touched.add(a)
            assert touched==T
            g=s.copy()
            for i in T:g[i]*=-1
            assert read(g)==base
            out.append(W(g))
        z,p,r,b=out
        assert b-p-r+z==8*sign*len(L)*len(M)
        print(n,q,sign,len(L),len(M),H-n,len(safe),same,*out,b-p-r+z,flush=True)
for n,q in ((100000,6),(1000000,6),(1000000,96)):run(n,q)
run(1040000,6,True)
