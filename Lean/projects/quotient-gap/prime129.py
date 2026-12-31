"""Full band. Integer sums with a common power-of-two denominator."""
from collections import Counter
from math import gcd,isqrt
from fractions import Fraction
def audit(n):
    H=isqrt(3*n*n)
    Q=1<<H.bit_length()
    P=[1]*(2*Q)
    mu=[1]*(2*Q)
    for p in range(2,2*Q):
        if P[p]==1:
            for a in range(p,2*Q,p):
                P[a]=p
                mu[a]*=-1
            for a in range(p*p,2*Q,p*p):mu[a]=0
    V=[a for a in range(n+1,H+1) if gcd(a,6)==1 and mu[a]]
    def K(t):return 1+int(3*n*n<2*t<=4*n*n)
    exact=Counter()
    mass=0
    W=0
    for a in V:
        for b in V:
            t=a*b
            r=t//max(P[a],P[b])
            v=mu[a]*mu[b]*K(t)
            assert exact[r]*v>=0
            exact[r]+=v
            mass+=abs(v)
            W+=v
    assert sum(map(abs,exact.values()))==mass
    hist=Counter(p.bit_length()-1 for p in range(5,2*Q) if P[p]==p)
    model=Counter()
    check=Counter()
    for u in range(1,H//5+1):
        if not mu[u] or gcd(u,6)!=1:continue
        for k in range(max(5,n//u+1,P[u]+1),H//u+1):
            j=k.bit_length()-1
            density=hist[j]*(Q>>j)
            for b in V:
                if P[b]>k:continue
                r=u*b
                v=-mu[u]*mu[b]*K(r*k)*(1 if P[b]==k else 2)
                model[r]+=density*v
                if P[k]==k:check[r]+=v
    assert check==exact
    total=Fraction(sum(model.values()),Q)
    cost=Fraction(sum(abs(Q*exact[r]-model[r]) for r in exact.keys()|model.keys()),Q)
    assert abs(W-total)<=cost
    print(n,len(V),len(exact),mass,W,total,cost,float(cost/n))
for n in (40,100,200,400,800,900,1600,2000,3200,6400):audit(n)
