"""Exact integer experiment. Each product is aggregated before squaring."""
from itertools import accumulate
from math import isqrt

def trial(X):
    h,H=32,128
    B=2*X+H
    mu=[1]*(B+1)
    prime=[True]*(B+1)
    for p in range(2,B+1):
        if prime[p]:
            for k in range(p,B+1,p):
                prime[k]=False
                mu[k]*=-1
            for k in range(p*p,B+1,p*p):
                mu[k]=0
    for U in sorted({3,5,11,isqrt(X)}):
        if U>=X: continue
        u=[0]+mu[1:U+1]+[0]*(B-U)
        partner=[0,1]+[0]*(B-1)
        square=[0]*(B+1)
        for m in range(1,U+1):
            for k in range(m,B+1,m): partner[k]-=u[m]
            for n in range(1,min(U,B//m)+1): square[m*n]+=u[m]*u[n]
        assert not any(partner[:U+1])
        left=[0]*(B+1)
        right=[0]*(B+1)
        for m in range(1,B+1):
            for n in range(1,B//m+1):
                left[m*n]+=(mu[m]-u[m])*partner[n]
                right[m*n]-=square[m]
        assert all(left[k]+right[k]+2*u[k]==mu[k] for k in range(1,B+1))
        def sums(v,r):
            c=list(accumulate([0]+[v[k] if k%6==r else 0 for k in range(1,B+1)]))
            return [H*(c[t+h]-c[t])-h*(c[t+H]-c[t]) for t in range(X,2*X)]
        A=D=I=T=0
        ys=[]
        for r in (1,5):
            a,d,y=[sums(v,r) for v in (left,right,mu)]
            assert all(x+z==w for x,z,w in zip(a,d,y))
            A+=sum(x*x for x in a)
            D+=sum(x*x for x in d)
            I+=2*sum(x*z for x,z in zip(a,d))
            T+=sum(x*x for x in y)
            ys.append(y)
        P=sum((x+y)**2 for x,y in zip(*ys))
        Q=sum((x-y)**2 for x,y in zip(*ys))
        assert P+Q==2*T and A+D+I==T
        print(X,U,A,D,I,T,P,Q,sep=',')
print('X,U,large,correction,cross,actual,principal,sign')
for X in (128,899,900,901,5005,10000):trial(X)
