"""Exact full inverse and strip test. Python 3 standard library."""
from math import gcd,isqrt
def check(n):
    r=isqrt(3*n*n)
    I=[a for a in range(1,r+1) if gcd(a,6)==1]
    mu=[1]*(r+1)
    prime=[True]*(r+1)
    for p in range(2,r+1):
        if prime[p]:
            for k in range(p,r+1,p):
                prime[k]=False
                mu[k]*=-1
            for k in range(p*p,r+1,p*p):mu[k]=0
    Z={a:[i for i in I if a%i==0] for a in I}
    R={a:{i:mu[a//i] for i in Z[a]} for a in I}
    for a in I:
        for i in Z[a]:
            assert sum(R[j].get(i,0) for j in Z[a])==int(i==a)
    K=lambda a,b:1+int(3*n*n<2*a*b<=4*n*n)
    H={a:{b:0 for b in I} for a in I}
    direct=0
    for x in I:
        if x<=n:continue
        for y in I:
            if y<=n:continue
            k=K(x,y)
            direct+=mu[x]*mu[y]*k
            for a,u in R[x].items():
                for b,v in R[y].items():
                    H[a][b]+=u*v*k
    assert H[1][1]==direct
    L=isqrt(n)
    T=sum(w*w for row in H.values() for w in row.values())
    core=sum(H[a][b]**2 for a in I if a<=L for b in I if b<=L)
    assert direct**2<=core<=T and (T-core)*L<=144*n**4
    if n>1:
        alpha={m:sum(mu[d] for d in Z[m] if d<=L) for m in I}
        assert all(alpha[m]==int(m==1) for m in I if m<=L)
        assert direct==-sum(alpha[m]*H[m][1] for m in I if m>L)
        assert direct==-sum(alpha[m]*alpha[k]*H[m][k] for m in I for k in I if max(m,k)>L)
    print(n,direct,L,core,T-core,T)
if __name__=='__main__':
    for n in [1,2,5,40,100,300,900,2000]:check(n)
