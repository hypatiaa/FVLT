"""Exact sign-sensitive lift audit. Run python lift_check.py > lift.csv."""
from math import isqrt
from itertools import accumulate

def sieve(h):
    mu=[1]*(h+1)
    primes=bytearray([1])*(h+1)
    for p in range(2,h+1):
        if primes[p]:
            for i in range(p,h+1,p):
                primes[i]=0
                mu[i]*=-1
            for i in range(p*p,h+1,p*p):
                mu[i]=0
    for i in range(h+1):
        if i%2==0 or i%3==0:
            mu[i]=0
    return mu

def determinant(A):
    # Fraction-free elimination. The two matrices below have nonzero leading minors.
    b=[row[:] for row in A]
    last=1
    for k in range(len(b)-1):
        pivot=b[k][k]
        assert pivot
        for i in range(k+1,len(b)):
            for j in range(k+1,len(b)):
                value=b[i][j]*pivot-b[i][k]*b[k][j]
                assert value%last==0
                b[i][j]=value//last
        last=pivot
    return b[-1][-1]

def audit(n,mu):
    h=isqrt(3*n*n)
    sites=[i for i in range(n+1,h+1) if mu[i]]
    s=[mu[i] for i in sites]
    d=len(s)
    P=list(accumulate(mu[:h+1]))
    T=sum(s)
    rows=[T+P[min(h,2*n*n//i)]-P[max(n,3*n*n//(2*i))] for i in sites]
    W=sum(x*y for x,y in zip(s,rows))
    assert abs(W)<=2*d*d
    q=isqrt(d)//2
    assert 3<=q and 8*q<=d and 4*q*q<=d
    ceiling=(4*d+2)*q*q
    def kernel(i,j):
        return 1+int(3*n*n<2*sites[i]*sites[j]<=4*n*n)
    for sign in [-1,1]:
        # Metric 4d I - sign K. Pick each shear to minimize its actual squared norm.
        g=[4*d*s[i]-sign*rows[i] for i in range(d)]
        c=[1]+[-1 if v>0 else 1 for v in g[1:]]
        B=[4*d*d]+[4*d*d+q*q*(4*d-sign*kernel(i,i))
                    +2*q*c[i]*g[i] for i in range(1,d)]
        assert min(B)-ceiling>=2*d*d
        assert all(v-sign*W>=ceiling for v in B)
        if n<=400:
            A=[[4*d*int(i==j)-sign*kernel(i,j) for j in range(d)] for i in range(d)]
            Y=[[s[i]*c[j]+q*int(i==j and j>0) for j in range(d)] for i in range(d)]
            assert all(all(row) for row in Y)
            assert determinant(Y)==s[0]*q**(d-1)
            for j in range(d):
                assert sum(Y[i][j]*A[i][k]*Y[k][j] for i in range(d)
                           for k in range(d))==B[j]-sign*W
            assert 0<determinant(A)*q**(2*(d-1))<=ceiling**d
        print(n,d,q,sign,W,d-1,min(B)-ceiling,2*d*d,int(n<=400),sep=',')

print('n,owners,q,metric_sign,W,index_exponent,min_B_minus_ceiling,trivial_budget,dense_checked')
mu=sieve(isqrt(3*200000**2))
for n in [200,250,300,350,400,900,1000,5000,16069,50000,100000,184020,200000]:
    audit(n,mu)
