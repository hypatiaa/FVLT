"""Finite diagnostic for grouped log frequencies. Run with Python 3."""
from math import log, sin, fsum
from cmath import exp
from collections import defaultdict
from pathlib import Path
import csv

X,M,U=5000,30,30
N=3*X//M
mu=[0,1]+[0]*(N-1)
for i in range(1,N+1):
    for n in range(2*i,N+1,i):
        mu[n]-=mu[i]
tail=[mu[n] if n>U else 0 for n in range(N+1)]
partner=[sum(tail[j] for j in range(1,n+1) if n%j==0) for n in range(N+1)]
assert (tail[55],partner[91],partner[97])==(1,1,-1)

def check(sw,odd):
    def chi(k):
        return {1:1,5:(-1)**odd}.get(k%6,0)
    a,b=(partner,tail) if sw else (tail,partner)
    A={i:a[i]*chi(i) for i in range(M+1,2*M+1) if a[i]*chi(i)}
    B={i:b[i]*chi(i) for i in range(X//(3*M)+1,N+1) if b[i]*chi(i)}
    C=defaultdict(int)
    for i in A:
        for j in B:
            C[i*j]+=A[i]*B[j]
    def value(f,t):
        return sum(c*exp(-1j*t*log(k))/k for k,c in f.items())
    for T in (0,1,64,1024):
        assert abs(value(A,T)*value(B,T)-value(C,T))<1e-11
        for name,f,D in (('product',C,X),('companion',B,X/M)):
            def beat(i,j):
                if i==j:return 2*T
                z=log(j)-log(i)
                return 2*sin(T*z)/z
            e=fsum(f[i]*f[j]*beat(i,j)/(i*j) for i in f for j in f)
            cap=72*(1+log(6*X))**17*(1+T/D)
            assert -1e-12<=e<=cap
            yield sw,odd,T,name,len(f),e,cap

if __name__=='__main__':
    with Path(__file__).with_name('mean101.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('swapped odd T series grouped_sites integral_float upper_bound'.split())
        for sw in (0,1):
            for odd in (0,1):
                w.writerows(check(sw,odd))
