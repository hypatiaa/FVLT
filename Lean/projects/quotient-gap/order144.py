"""Run beside omegaLocal.py and cut142.py, Python standard library only."""
import contextlib,io
from bisect import bisect_right
from omegaLocal import levels,match
with contextlib.redirect_stdout(io.StringIO()):
    from cut142 import twins,score

def run(n):
    w=levels(n)
    V=set(w)
    def z(a):
        return int(2*a*a>3*n*n)+int(a*a>2*n*n)
    def masses(A):
        return tuple(sum((-1)**w[a] for a in A if z(a)==j) for j in range(3))
    def power(A,k):
        f=[0]*k
        for a in A:f[a%k]+=(-1)**w[a]
        return k*sum(t*t for t in f)
    def spectrum(A):
        def g(k):return power(A,k)-power(A,k//3)
        return [g(3*2**j)-(g(3*2**(j-1)) if j else 0) for j in range(6)]
    def chk(A,G):
        T=sorted(A)
        B=set()
        for a,b,c,d in G:
            assert len({a,b,c,d})==4 and B.isdisjoint((a,b,c,d))
            B.update((a,b,c,d))
            assert z(a)==z(c)==0 and z(b)==z(d)==2
            for x,y in ((a,b),(c,d)):
                assert 2*x*T[-1]<=4*n*n and 2*y*T[0]>3*n*n
                assert bisect_right(T,3*n*n//(2*x))==bisect_right(T,2*n*n//y)
        assert B<=A and masses(B)==(0,0,0)
        return B
    paid=set()
    free=set()
    batches=[]
    T=V.copy()
    for R in (6,12,24,48,96,192,384,768):
        M=match({a:w[a] for a in sorted(T)},R)
        P=set(M)|set(M.values())
        assert P<=T and len(P)==2*len(M)
        paid.update(P)
        T-=P
        Q,_,G=twins(n,{a:w[a] for a in sorted(T)})
        assert Q==chk(T,G)
        batches.append(G)
        free.update(Q)
        T-=Q
    A=V-paid
    assert len(V)==len(paid)+len(free)+len(T)
    assert masses(A)==masses(T)
    def W(J):return score(n,{a:w[a] for a in J})
    assert W(A)==W(T)
    print(n,len(V),len(paid),len(free),len(T),len(V)-2*sum(z(a)==0 for a in V),masses(A),W(A))
    if n==100000:print('primitive',spectrum(A),spectrum(T))
    for G in batches:A-=chk(A,G)
    assert A==T
for n in (900,2000,5000,10000,100000):run(n)
