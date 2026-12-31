"""Exact integer experiment. Run beside omegaLocal.py."""
from omegaLocal import levels,match
from bisect import bisect_right
from collections import defaultdict

def audit(n,w):
    V=sorted(w)
    m=len(V)
    l,u=V[0],V[-1]
    def cuts(a):
        return bisect_right(V,3*n*n//(2*a)),bisect_right(V,2*n*n//a)
    T={a:cuts(a) for a in V}
    D={a:2*(j-i)-m for a,(i,j) in T.items()}
    assert max(D.values())+max(D[l],D[u])<0
    L=[a for a,(i,j) in T.items() if i and j==m]
    H=[a for a,(i,j) in T.items() if not i and j<m]
    assert l in L and u in H
    assert all(0<=i<j<=m and (i or j<m) for i,j in T.values())
    assert 2*max(L)**2<=3*n*n and min(H)**2>2*n*n
    assert 2*min(L)*min(H)>3*n*n and max(L)*max(H)<=2*n*n
    sig=defaultdict(list)
    for a in L:sig[T[a][0],0].append(a)
    for b in H:sig[T[b][1],1].append(b)
    keys=sorted({t for t,_ in sig})
    eligible=set()
    pairs=defaultdict(list)
    capacity=0
    raw=set()
    for t in keys:
        A,B=sig[t,0],sig[t,1]
        if not A or not B:continue
        capacity+=min(len(A),len(B))
        eligible.update(A+B)
        for a in A:
            for b in B:
                raw.add((a,b))
                if w[a]%2==w[b]%2:pairs[w[a],w[b]].append((a,b))
    groups=[]
    P=set()
    for i,j in sorted(pairs):
        if i%2==0:continue
        for a,b in pairs[i,j]:
            if a in P or b in P:continue
            for di,dj in ((1,1),(-1,-1),(1,-1),(-1,1)):
                Y=pairs.get((i+di,j+dj),[])
                while Y and (Y[-1][0] in P or Y[-1][1] in P):Y.pop()
                if Y:
                    c,d=Y.pop()
                    groups.append((a,b,c,d))
                    P.update((a,b,c,d))
                    break
    survivors=[a for a in V if a not in P]
    counts=defaultdict(list)
    for b in H:
        if b not in P:counts[bisect_right(survivors,2*n*n//b)].append(b)
    left={(a,b) for a in L if a not in P for b in counts[bisect_right(survivors,3*n*n//(2*a))]}
    assert left=={(a,b) for a,b in raw if a not in P and b not in P}
    levelsLeft={(w[a],w[b]) for a,b in left if w[a]%2==w[b]%2}
    assert not any((i+di,j+dj) in levelsLeft for i,j in levelsLeft for di in (-1,1) for dj in (-1,1))
    assert len(P)==4*len(groups) and P<=eligible
    for a,b,c,d in groups:
        assert T[a][0]==T[b][1] and T[c][0]==T[d][1]
        assert w[a]%2==w[b]%2==1 and w[c]%2==w[d]%2==0
        assert abs(w[a]-w[c])==abs(w[b]-w[d])==1
    def calc(A):
        f=[0]
        for a in V:f.append(f[-1]+((-1)**w[a] if a in A else 0))
        return f[-1],f[-1]**2+sum((-1)**w[a]*(f[T[a][1]]-f[T[a][0]]) for a in A)
    mass,W=calc(w)
    assert (mass,W)==calc(w.keys()-P)
    assert sum(D[b] for b in P)==0
    print(n,m,m-len(eligible),m-2*capacity,len(groups),mass,W,len(raw),len(left),flush=True)
    return T
if __name__=='__main__':
    for n in (900,2000,5000,10000,100000,1000000):
        w=levels(n)
        T=audit(n,w)
        if n==100000:
            L=match(w,6)
            assert L[131891]==131897
            U=sorted(w.keys()-L.keys()-set(L.values()))
            assert {113731,151639,113249,150995}<=set(U)
            assert T[113731][0]!=T[151639][1]
            assert bisect_right(U,131890)==bisect_right(U,131892)
