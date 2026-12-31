from fractions import Fraction as F
from math import comb,gcd,isqrt
from itertools import accumulate
from pathlib import Path
for k in range(5):
    lo=F(102,100)**2*F(5,4)**k
    hi=lo*F(1001,1000)**4
    assert (hi<F(3,2) if k<2 else F(3,2)<lo<=hi<2 if k==2 else lo>2)
assert comb(4,2)==6
def run(n):
    H=isqrt(3*n*n)
    U=isqrt(isqrt(n))
    A=isqrt(isqrt(isqrt(n**5)))
    f=[1]*(H+1)
    prime=[True]*(H+1)
    for p in range(2,H+1):
        if prime[p]:
            for i in range(p,H+1,p):
                prime[i]=False
                f[i]*=-1
            for i in range(p*p,H+1,p*p): f[i]=0
    for i in range(H+1):
        if gcd(i,6)!=1: f[i]=0
    b=[0]*(H+1)
    b[1]=1
    for i in range(1,U+1):
        for j in range(1,H//i+1):
            if gcd(j,6)==1:b[i*j]-=f[i]
    assert not any(b[:U+1])
    T,C=[0]*(H+1),[0]*(H+1)
    for i in range(A+1,H//(U+1)+1):
        if f[i]:
            for j in range(U+1,H//i+1):T[i*j]+=f[i]*b[j]
    for i in range(1,A+1):
        if f[i]:
            for j in range(1,U+1):
                if f[j]:
                    d=i*j
                    for k in range(n//d+1,H//d+1):
                        if gcd(k,6)==1:C[d*k]+=f[i]*f[j]
    V=range(n+1,H+1)
    assert all(T[x]-C[x]==f[x] for x in V)
    def B(p,q):
        P=list(accumulate(q))
        return sum(p[x]*(P[H]-P[n]+P[min(H,2*n*n//x)]-P[max(n,3*n*n//(2*x))]) for x in V)
    row=B(T,T),-2*B(T,C),B(C,C)
    assert sum(row)==B(f,f)
    print(n,*row,sum(row))
for n in (65536,262144,1048576):run(n)

def cutoff_test(q):
    n=q**4
    H=isqrt(3*n*n)
    f=[int(gcd(i,6)==1) for i in range(H+1)]
    for p in range(5,H+1):
        if f[p]!=1 or any(p%d==0 for d in range(2,isqrt(p)+1)):continue
        for j in range(p,H+1,p): f[j]*=-1
        for j in range(p*p,H+1,p*p): f[j]=0
    def T(A,U):
        b=[0]*(H+1)
        b[1]=1
        for d in range(1,U+1):
            for j in range(1,H//d+1):
                if gcd(j,6)==1:b[d*j]-=f[d]
        ans=[0]*(H+1)
        for a in range(A+1,H+1):
            for e in range(n//a+1,H//a+1):ans[a*e]+=f[a]*b[e]
        return ans
    r,s=q+q//2,2*q
    D=[0]*(H+1)
    for i in range(q+1,r+1):
        for j in range(r+1,s+1):
            for d in range(n//(i*j)+1,H//(i*j)+1):
                if gcd(d,6)==1:D[d*i*j]+=f[i]*f[j]
    assert D==[a-b-c+d for a,b,c,d in zip(T(r,s),T(q,s),T(r,r),T(q,r))]
    print(q,sum(map(abs,D)))
for q in (8,10,12):cutoff_test(q)
