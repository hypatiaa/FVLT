"""Exact signed Gram test. Run alongside omegaLocal.py."""
from omegaLocal import levels
from bisect import bisect_right
def test(n,q=1):
    w=levels(n)
    V=sorted(w)
    def group(lo,hi,k):
        return [a for a in V if (a-1)%q==0 and lo*n<100*a<=hi*n and w[a]==k and (k==1 or a%7==0)]
    A,B,P=group(105,106,1),group(145,152,2),group(138,141,1)
    m=min(len(A),len(B),len(P))
    if not m:return
    N=sorted(A[:m]+B[:m])
    P=P[:m]
    R=sorted(set(V)-set(N)-set(P))
    assert len(V)==len(R)+3*m
    def dot(S,T):
        F=[0]
        for a in T:F.append(F[-1]+(-1)**w[a])
        return sum((-1)**w[a]*(F[-1]+F[bisect_right(T,2*n*n//a)]-
            F[bisect_right(T,3*n*n//(2*a))]) for a in S)
    d=2*m*m
    assert (dot(P,P),dot(P,N),dot(N,N))==(d,0,-d)
    x,y,r=dot(P,R),dot(N,R),dot(R,R)
    z=dot(V,V)
    assert z==r+2*(x+y)
    dp=d*(r+2*y-d)-x*x
    dn=-d*(r+2*x+d)-y*y
    assert (dp+(x+d)**2,dn+(y-d)**2)==(d*z,-d*z)
    print(n,q,m,x,y,r,z,dp,dn,max(0,-dp,-dn)/(d*n),flush=True)
for n in (900,2000,5000,10000,20000,50000,100000,200000,500000,1000000):test(n)
for q in (3,6,12,24,48,96):test(1000000,q)
