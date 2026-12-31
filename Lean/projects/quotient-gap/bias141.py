from math import log, gcd, isqrt, fsum
from collections import defaultdict

def factors(a):
    s=[]
    for p in range(2,isqrt(a)+1):
        if a%p==0:
            a//=p
            if a%p==0:return []
            s.append(p)
    return s+([a] if a>1 else [])

def run(n):
    assert n%10==0
    L=log(n)
    raw,adj=defaultdict(float),defaultdict(float)
    Z={}
    rec=gap=0.
    X=Y=0
    for i in range(1,n//10+1):
        a=n+i
        b=a+n//2
        for t,s in ((a,1),(b,-1)):
            ps=factors(t) if gcd(t,6)==1 else []
            Z[t]=s*(-1)**len(ps) if ps else 0
            for p in ps:
                raw[t//p]+=Z[t]*log(p)/log(t)
                adj[t//p]+=Z[t]*log(p)/L
        X+=Z[a]
        Y-=Z[b]
        x,y=Z[a]*log(a)/L,-Z[b]*log(b)/L
        p,q=L/log(a),L/log(b)
        rec+=p*(x-y)
        gap+=(p-q)*y
    assert abs(rec+gap-(X-Y))<1e-7 and abs(fsum(raw.values())-(X-Y))<1e-7
    assert abs(fsum(adj.values())-fsum(z*log(t)/L for t,z in Z.items()))<1e-7
    def energy(k):
        r=[0]*k
        for t,z in Z.items():r[t%k]+=z
        return k*sum(z*z for z in r)
    def primitive(k):
        return energy(k)-energy(k//3)-(energy(k//2)-energy(k//6) if k%2==0 else 0)
    print(n,X,Y,round(rec,5),round(gap,5),*[round(fsum(v*v for v in d.values()),4) for d in (raw,adj)],
          [primitive(3*2**j) for j in range(6)])
for n in (900,2000,10000,100000):run(n)
