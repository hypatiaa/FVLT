"""Exact arithmetic. Maximum cardinality by augmenting paths from odd Omega."""
from math import gcd,isqrt
from bisect import bisect_left,bisect_right
from collections import deque

def levels(n):
    H=isqrt(3*n*n)
    w=[0]*(H+1)
    ok=[True]*(H+1)
    for p in range(2,H+1):
        if w[p]:continue
        for a in range(p,H+1,p):w[a]+=1
        for a in range(p*p,H+1,p*p):ok[a]=False
    return {a:w[a] for a in range(n+1,H+1) if ok[a] and gcd(a,6)==1}

def match(w,R):
    A=[a for a in w if w[a]%2]
    B=[b for b in w if not w[b]%2]
    E={a:[b for b in B[bisect_left(B,a-R):bisect_right(B,a+R)] if abs(w[a]-w[b])==1] for a in A}
    L,D={},{}
    for a in A:
        todo=deque([a])
        prev={}
        while todo:
            x=todo.popleft()
            for y in E[x]:
                if y in prev: continue
                prev[y]=x
                if y in D:todo.append(D[y]);continue
                while True:
                    x=prev[y]
                    old=L.get(x)
                    L[x]=y
                    D[y]=x
                    if old is None:break
                    y=old
                todo.clear()
                break
    # Independent upper certificate: vertex cover of equal cardinality.
    U=set(A)-L.keys()
    todo=deque(U)
    T=set()
    while todo:
        a=todo.popleft()
        for b in E[a]:
            T.add(b)
            assert b in D
            if D[b] not in U:U.add(D[b]);todo.append(D[b])
    cover=(set(A)-U)|T
    assert len(cover)==len(L)==len(set(L.values()))
    assert all(a in cover or b in cover for a in A for b in E[a])
    assert all(b in E[a] for a,b in L.items())
    return L

def run(n):
    w=levels(n)
    s={a:(-1)**j for a,j in w.items()}
    def q(A,B):
        return sum(s[a]*s[b]*(1+(3*n*n<2*a*b<=4*n*n)) for a in sorted(A) for b in sorted(B))
    W=q(w,w)
    for R in [6,12,24,48,n]:
        L=match(w,R)
        P=set(L)|set(L.values())
        U=w.keys()-P
        a,b,c=q(P,P),2*q(P,U),q(U,U)
        assert W==a+b+c and sum(s[x] for x in P)==0
        # Sweep signed prefix and simultaneous open intervals on integer cuts.
        H=isqrt(3*n*n)
        delta=[0]*(H+1)
        F=[0]*(H+1)
        for i,j in L.items():
            lo,hi=sorted((i,j))
            delta[lo]+=1
            delta[hi]-=1
            F[lo]+=s[lo]
            F[hi]-=s[lo]
        for i in range(1,H+1):
            delta[i]+=delta[i-1]
            F[i]+=F[i-1]
        assert max(delta)<=R and max(map(abs,F))<=max(delta)
        def z(b):
            return F[min(H,2*n*n//b)]-F[min(H,3*n*n//(2*b))]
        assert sum(s[i]*z(i) for i in w)+sum(s[i]*z(i) for i in U)==a+b
        price=sum(abs(z(i)) for i in w)+sum(abs(z(i)) for i in U)
        assert abs(W-c)<=price<=2*R*(len(w)+len(U))
        print(n,R,len(w),len(P)//2,len(U),len(U)**2,a,b,c,W,max(delta),max(map(abs,F)),price)

if __name__=='__main__':
    print('n radius sites pairs unused unused^2 matched mixed unusedSigned W peakOpen peakSigned price')
    for n in (40,900,2000,5000):run(n)
