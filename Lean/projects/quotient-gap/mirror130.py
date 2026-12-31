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
    hist=Counter(p.bit_length()-1 for p in range(5,2*Q) if P[p]==p)
    pfx=[0]
    for k in range(1,H+1):
        j=k.bit_length()-1
        pfx.append(pfx[-1]+(Q if P[k]==k and k>=5 else 0)-hist[j]*(Q>>j))
    response=Counter()
    for u in range(1,H//5+1):
        if not mu[u] or gcd(u,6)!=1:continue
        low=max(5,n//u+1,P[u]+1)
        high=H//u
        if low>high:continue
        for b in V:
            l=max(low,P[b])
            if l>high:continue
            i=max(l-1,3*n*n//(2*u*b))
            j=min(high,2*n*n//(u*b))
            diff=pfx[high]-pfx[l-1]+(pfx[j]-pfx[i] if i<j else 0)
            tie=(pfx[l]-pfx[l-1])*K(u*b*l) if l==P[b] else 0
            response[b]-=mu[u]*(2*diff-tie)
    signed=sum(mu[b]*response[b] for b in V)
    if n<=6400:
        E=Counter()
        for u in range(1,H//5+1):
            if not mu[u] or gcd(u,6)!=1:continue
            for k in range(max(5,n//u+1,P[u]+1),H//u+1):
                j=k.bit_length()-1
                e=(Q if P[k]==k else 0)-hist[j]*(Q>>j)
                for b in V:
                    if P[b]<=k:E[b]-=mu[u]*e*K(u*b*k)*(1 if P[b]==k else 2)
        assert E==response
    def greedy(order):
        k=cost=0
        while k<len(order):
            a=order[k]
            if k+1<len(order) and mu[a]!=mu[order[k+1]]:
                cost+=abs(response[a]-response[order[k+1]])
                k+=2
            else:
                cost+=abs(response[a])
                k+=1
        return cost
    A=[response[b] for b in V if mu[b]>0]
    B=[response[b] for b in V if mu[b]<0]
    A.extend([0]*max(0,len(B)-len(A)))
    B.extend([0]*(len(A)-len(B)))
    dif=[x-y for x,y in zip(sorted(A),sorted(B))]
    budget=sum(map(abs,dif))
    assert sum(dif)==signed
    costs=[sum(abs(response[b]) for b in V),greedy(V),greedy(sorted(V,key=lambda b:(P[b],b))),budget]
    assert abs(signed)<=budget<=min(costs)
    energy=sum(d*d for d in dif)
    assert 2*Q*budget<=len(dif)*Q*Q+energy
    print(n,len(V),Fraction(signed,Q),Fraction(budget,Q),*[round(c/(Q*n),4) for c in costs],
          'pairs',len(dif),'energy/n',round(energy/(Q*Q*n),5),'exact',Fraction(energy,Q*Q),flush=True)
for n in (40,100,200,400,800,900,1600,2000,3200,6400,12800,25600):audit(n)
