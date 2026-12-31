from math import gcd, isqrt

def mu(a):
    s=1
    for p in range(2,isqrt(a)+1):
        if a%p==0:
            a//=p
            if a%p==0: return 0
            s=-s
    return -s if a>1 else s

for n in (40,900,2000,10000,100000):
    A,B=([a for a in range(lo+1,hi+1) if gcd(a,6)==1 and mu(a)]
        for lo,hi in ((n,11*n//10),(3*n//2,8*n//5)))
    m=min(len(A),len(B))
    a,b=A[:m],B[:m]
    assert len(set(a+b))==2*m
    x,y=sum(map(mu,a)),sum(map(mu,b))
    q=x*x+4*x*y+y*y
    if n<=2000:
        for g,w in ((mu,q),(lambda i:1 if i<=11*n//10 else -1,-2*m*m)):
            assert w==sum(g(i)*g(j)*(1+(3*n*n<2*i*j<=4*n*n)) for i in a+b for j in a+b)
    print(n,len(A),len(B),m,x,y,q,2*m*m,3*(x*x+y*y))
