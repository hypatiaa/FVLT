from math import gcd,isqrt
from collections import Counter,defaultdict
def mobius(a):
    r=1
    for d in range(2,isqrt(a)+1):
        if a%d==0:
            a//=d
            if a%d==0:return 0
            r=-r
    return -r if a>1 else r
def audit(n):
    V={a:mobius(a) for a in range(n+1,isqrt(3*n*n)+1) if gcd(a,6)==1 and mobius(a)}
    M=3
    while M<=max(V):M*=2
    C=Counter()
    P=Counter()
    signs={}
    diag=0
    for a in V:
        for b in V:
            p=a*b
            w=V[a]*V[b]*(1+int(3*n*n<2*p<=4*n*n))
            assert signs.setdefault(p,w)==w
            C[a,p%M]+=w
            P[p]+=w
            diag+=w*w
    assert len(C)==len(V)**2 and diag<=4*n*n
    def E(c):return sum(x*x for x in c.values())
    energy=[E(C)]
    assert energy[0]==diag
    m=M
    while m>3:
        m//=2
        child=Counter()
        for (a,p),w in C.items():child[a%m,p%m]+=w
        energy.append(E(child))
        C=child
    W=sum(P.values())
    energy.append(W*W)
    energy.reverse()
    terms=[x-y for x,y in zip(energy,energy[1:])]
    assert sum(terms)+diag==W*W
    cap=sum(max(0,x) for x in terms)
    assert W*W<=diag+cap
    print(n,M,W,E(P),diag,cap,round(cap/(n*n),6))
    if n==900:print('initial then signed losses',terms)
for n in (450,899,900,901,1800,3600):audit(n)
