"""Rational certificate for the fourth power, with left-endpoint atoms."""
from fractions import Fraction as F
from math import comb

def log_bounds(x):
    y=F(x-1,x+1)
    a=2*sum(y**(2*j+1)/(2*j+1) for j in range(24))
    return a,a+2*y**49/(49*(1-y*y))
r0=F(17320508,10**7)
r1=r0+F(1,10**7)
assert r0**2<3<r1**2
l2,h2=log_bounds(2)
l3,h3=log_bounds(3)
l,h=l3/2,h3/2
alpha0,alpha1=l2/h-1,h2/l-1
N=1024
J=268
L=F(5493,10000)
H=F(9641,10000)
D=F(15358,10000)
assert D<5-2*r1
eps=max(abs(2*r-F(5,2)-H) for r in (r0,r1))
eps+=2*max(abs(x-L) for x in (l,h))
eps+=L*F(7,2)*max(abs(x-F(J,N)) for x in (alpha0,alpha1))
assert eps<F(1,3000)
den=20000*N
w=[5493*(-4 if i<J else -1 if i<N-J else 3) for i in range(N)]
m=F(sum(map(abs,w)),den)
assert H+m+eps<F(161,100)
w.append(int(den*H))
def square(v):
    out=[0]*(2*len(v)-1)
    for i,a in enumerate(v):
        for j,b in enumerate(v):
            out[i+j]+=a*b
    return out
p=square(square(w))
disc=F(sum(map(abs,p)),den**4)
shift=sum(comb(4,k)*H**(4-k)*m**(k-1)*(k-1)*7*L/N for k in range(1,5))
perturb=4*F(161,100)**3/3000
print('integer numerator',sum(map(abs,p)),'denominator',den**4)
for v in [eps,disc/D**4,shift/D**4,perturb/D**4,(disc+shift+perturb)/D**4]:
    print(float(v))
assert (disc+shift+perturb)/D**4<F(99,100)
assert F(99,100)**256*9<1
assert disc/D**4<F(977,1000)
assert shift/D**4<F(5,1000)
assert perturb/D**4<F(11,10000)

# Cross-check the signed expansion without floating-point subtraction.
from math import gcd,isqrt
from itertools import accumulate
def actual(n):
    top=isqrt(3*n*n)
    f=[1]*(top+1)
    primes=[True]*(top+1)
    for p in range(2,top+1):
        if primes[p]:
            for j in range(p,top+1,p):
                primes[j]=False
                f[j]*=-1
            for j in range(p*p,top+1,p*p):f[j]=0
    f=[v if gcd(j,6)==1 else 0 for j,v in enumerate(f)]
    one=[1]*(top+1)
    def B(u,v):
        s=list(accumulate(v))
        return sum(u[j]*(s[top]-s[n]+s[min(top,2*n*n//j)]-s[max(n,3*n*n//(2*j))]) for j in range(n+1,top+1))
    A,P,W=B(one,one),B(f,one),B(f,f)
    v=[A*j-P for j in f]
    assert B(v,one)==0
    assert A*A*W==A*P*P+B(v,v)
    print(n,A,P,W,F(P*P,A),F(B(v,v),A*A))
for n in [900,2000,65536,262144,1048576]:actual(n)
# Independent integer cross-check by packed polynomial multiplication.
for bins in [1024,2048,4096]:
    j=268*bins//1024
    den2=20000*bins
    # Separate positive and negative terms to avoid signed carries.
    co=[5493*(-4 if i<j else -1 if i<bins-j else 3) for i in range(bins)]+[9641*2*bins]
    assert sum(map(abs,co))**4<2**128
    def pack(sign):
        return int.from_bytes(b''.join(max(sign*x,0).to_bytes(16,'little') for x in co),'little')
    pos,neg=pack(1),pack(-1)
    def unpack(num):
        data=num.to_bytes(16*(4*bins+1),'little')
        return [int.from_bytes(data[i:i+16],'little') for i in range(0,len(data),16)]
    even=unpack(pos**4+6*pos**2*neg**2+neg**4)
    odd=unpack(4*pos**3*neg+4*pos*neg**3)
    out=[a-b for a,b in zip(even,odd)]
    if bins==1024:assert out==p
    bound=(F(sum(map(abs,out)),den2**4)+shift*N/bins+perturb)/D**4
    print('alternate bound',bins,float(bound))
    assert bound<F(98258,100000)
