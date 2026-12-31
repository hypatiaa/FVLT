from itertools import accumulate
from math import isqrt,gcd,log,sqrt,pi

def run(n):
    H=isqrt(3*n*n)
    M=isqrt(4*n-1)+1
    U=isqrt(isqrt(n))
    prime=bytearray([1])*(H+1)
    f=[1]*(H+1)
    for p in range(2,H+1):
        if prime[p]:
            for i in range(2*p,H+1,p):prime[i]=0
            for i in range(p,H+1,p):
                f[i]*=-1
            for i in range(p*p,H+1,p*p):f[i]=0
    for i in range(H+1):
        if gcd(i,6)>1:f[i]=0

    S,R=[0]*(H+1),[0]*(H+1)
    for p in range(2*M+1,H+1):
        if prime[p]:
            for k in range(n//p+1,H//p+1):
                x=p*k
                assert S[x]==R[x]==0 and f[x]==-f[k]
                (S if k<=U else R)[x]=f[x]
    T=[a-b-c for a,b,c in zip(f,S,R)]
    def B(v,w):
        P=list(accumulate(w))
        return sum(v[i]*(P[H]-P[n]+P[min(H,2*n*n//i)]-P[max(n,3*n*n//(2*i))]) for i in range(n+1,H+1))
    pop=[S,R,T]
    vals=[[B(x,y) for y in pop] for x in pop]
    assert sum(map(sum,vals))==B(f,f)
    assert vals==[list(row) for row in zip(*vals)]
    print(n,[sum(x[n+1:]) for x in pop],vals,B(f,f))
for n in (4096,65536,1048576):run(n)

# Count primes up to each required floor(X/k) without sieving to X.
def counts(X):
    r=isqrt(X)
    V=[X//j for j in range(1,r+1)]
    V+=list(range(V[-1]-1,0,-1))
    d={v:v-1 for v in V}
    for p in range(2,r+1):
        if d[p]==d[p-1]:continue
        a=d[p-1]
        for v in V:
            if v<p*p:break
            d[v]-=d[v//p]-a
    return d
def mass(n):
    U=isqrt(isqrt(n))
    H=isqrt(3*n*n)
    a,b=counts(n),counts(H)
    f=[1]*(U+1)
    for m in range(2,U+1):
        f[m]=-sum(f[i] for i in range(1,m) if m%i==0)
    V=-sum(f[k]*(b[H//k]-a[n//k]) for k in range(1,U+1) if gcd(k,6)==1)
    print(n,U,V,V*log(n)**2/(H-n))
    return V
assert mass(1048576)==-6639
for m in (40,60,80,100,120,160,200,250,300):mass(m**4)
