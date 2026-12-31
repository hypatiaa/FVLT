from omegaLocal import levels,match
from bisect import bisect_right
from collections import defaultdict

def twins(n,w,eligible=None):
    V=sorted(w)
    s={a:(-1)**w[a] for a in V}
    def rank(a,r):
        return bisect_right(V,r*n*n//(2*a))
    lo,hi=defaultdict(list),defaultdict(list)
    for a in V:
        if eligible is not None and a not in eligible:continue
        t,u=rank(a,3),rank(a,4)
        if u==len(V) and 0<t<len(V):lo[t,s[a]].append(a)
        if t==0 and 0<u<len(V):hi[u,s[a]].append(a)
    bags=defaultdict(list)
    for key in sorted(lo):
        for a,c in zip(lo[key],hi[key]):
            bags[w[a],w[c]].append((a,c))
    groups=[]
    for i,j in sorted(bags):
        if i%2==0:continue
        A=bags[i,j]
        for di,dj in ((1,1),(-1,-1),(1,-1),(-1,1)):
            B=bags.get((i+di,j+dj),[])
            while A and B:groups.append((*A.pop(),*B.pop()))
    removed={a for g in groups for a in g}
    assert len(removed)==4*len(groups)
    def K(a,b):return 1+(3*n*n<2*a*b<=4*n*n)
    for a,c,d,e in groups:
        assert abs(w[a]-w[d])==abs(w[c]-w[e])==1
        assert s[a]==s[c]==-s[d]==-s[e]
        assert rank(a,4)==rank(d,4)==len(V) and rank(c,3)==rank(e,3)==0
        assert rank(a,3)==rank(c,4) and rank(d,3)==rank(e,4)
        if n<=10000:assert all(K(a,b)+K(c,b)==K(d,b)+K(e,b)==3 for b in V)
    def W(A):
        L=[0]
        for a in V:L.append(L[-1]+s[a]*(a in A))
        return L[-1]**2+sum(s[a]*(L[rank(a,4)]-L[rank(a,3)]) for a in A)
    assert W(w)==W(w.keys()-removed)
    return removed, W(w),groups

def score(n,w):
    V=sorted(w)
    F=[0]
    for a in V:F.append(F[-1]+(-1)**w[a])
    return F[-1]**2+sum((-1)**w[a]*(F[bisect_right(V,2*n*n//a)]-F[bisect_right(V,3*n*n//(2*a))]) for a in V)

for n in (900,2000,5000,10000,100000,1000000):
    w=levels(n)
    P,W,G=twins(n,w)
    print('full',n,len(w),len(G),W,G[:1],flush=True)
    V=sorted(w)
    for r in (2,4,6):
        I={a for i,a in enumerate(V) if (not i or a-V[i-1]>r) and (i+1==len(V) or V[i+1]-a>r)}
        if n<=100000:
            J,_,H=twins(n,w,I)
            print('all-isolated',n,r,len(I),len(H),H[:1])
    if n>100000:continue
    used=set()
    def drop(T):
        assert T<=w.keys() and used.isdisjoint(T)
        used.update(T)
        for a in T:del w[a]
    mass=sum((-1)**j for j in w.values())
    V=sorted(w)
    isolated={a for i,a in enumerate(V) if (not i or a-V[i-1]>6) and (i+1==len(V) or V[i+1]-a>6)}
    diffs=[]
    for R in (6,12,24,48,96,192,384,768):
        L=match(w,R)
        if n==100000 and R==6:assert L[131891]==131897
        T=set(L)|set(L.values())
        before=score(n,w)
        drop(T)
        if R==6:assert isolated<=w.keys()
        P,v,G=twins(n,w)
        assert v==score(n,w)
        for g in G:
            if isolated.intersection(g):
                print('isolated',isolated,g,[w[a] for a in g],
                      [(3*n*n//(2*a),2*n*n//a) for a in g])
                print('rank',[(bisect_right(sorted(w),3*n*n//(2*a)),bisect_right(sorted(w),2*n*n//a)) for a in g])
        drop(P)
        assert v==score(n,w) and mass==sum((-1)**j for j in w.values())
        diffs.append(before-v)
        print('pass',R,len(L),len(G),len(P&isolated),len(w),v,before-v,flush=True)
    assert W==sum(diffs)+score(n,w)
    print('total',n,len(isolated),len(isolated&w.keys()),mass,sum(diffs),sum(map(abs,diffs)),flush=True)
