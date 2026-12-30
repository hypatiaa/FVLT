"""Run python cut_check.py > cuts.csv. All sums use integer endpoints."""
from bisect import bisect_right
from math import gcd,isqrt
from itertools import product,combinations
from itertools import accumulate

def sieve(H):
    mu=[1]*(H+1)
    prime=bytearray([1])*(H+1)
    for p in range(2,H+1):
        if prime[p]:
            for i in range(p,H+1,p):
                prime[i]=0
                mu[i]*=-1
            for i in range(p*p,H+1,p*p):
                mu[i]=0
    for i in range(0,H+1,2): mu[i]=0
    for i in range(0,H+1,3): mu[i]=0


    return mu

def optimal(x):
    P=list(accumulate(x,initial=0))
    T=P[-1]
    assert T>=0
    M=list(accumulate(P,max))
    B=max(-min(P),max(P)-T,(max(m-p for m,p in zip(M,P))+1)//2)
    A=x.count(1)
    U=[0]
    for i,v in enumerate(x,1):
        A-=int(v==1)
        u=max(0,M[i]-B,T-A)
        assert u==U[-1] or (v==1 and u==U[-1]+1)
        U.append(u)
    assert U[-1]==T and max(abs(p-u) for p,u in zip(P,U))==B
    return B,P,U

def brute():
    count=0
    for n in range(13):
        for x in product([-1,1],repeat=n):
            if sum(x)<0: continue
            B,P,U=optimal(x)
            best=n+1
            for omit in combinations([j for j,v in enumerate(x) if v==1],sum(x)):
                f=peak=0
                for i,v in enumerate(x):
                    if i not in omit: f+=v
                    peak=max(peak,abs(f))
                best=min(best,peak)
            assert best==B
            count+=1
    return count

def fixed_order(V,pos,neg):
    # Keep the exact same unused sites. Repair pairs by exchanging partners.
    neg=neg.copy()
    for i,p in enumerate(pos):
        if gcd(V[p],V[neg[i]])==1: continue
        for offset in range(1,len(pos)):
            j=(i+offset)%len(pos)
            if gcd(V[p],V[neg[j]])==1 and gcd(V[pos[j]],V[neg[i]])==1:
                neg[i],neg[j]=neg[j],neg[i]
                break
    return neg

def audit(n,V,x):
    if sum(x)<0: x=[-v for v in x]
    B,P,U=optimal(x)
    T=P[-1]
    spare={i for i in range(len(x)) if U[i+1]>U[i]}
    pos=[i for i,v in enumerate(x) if v>0 and i not in spare]
    neg=[i for i,v in enumerate(x) if v<0]
    assert len(pos)==len(neg) and len(spare)==T
    neg=fixed_order(V,pos,neg)
    seen=set()
    cuts=[0]*len(x)
    for i,j in zip(pos,neg):
        assert i not in seen and j not in seen
        seen.update([i,j])
        d,e=sorted((V[i],V[j]))
        g=gcd(d,e)
        assert g==1 and d+e>isqrt(3*n*n)
        a,b=d//g,e//g
        q=a+b
        t=pow(a,-1,q)
        u=(a*t-1)//q
        assert q%2==0 and a*(t-u)-b*u==1
        cuts[i]+=1
        cuts[j]-=1
    assert list(accumulate(cuts,initial=0))==[p-u for p,u in zip(P,U)]
    R=[T+P[bisect_right(V,2*n*n//d)]-P[bisect_right(V,3*n*n//(2*d))] for d in V]+[T]
    W=sum(v*r for v,r in zip(x,R))
    matched=sum(R[i]-R[j] for i,j in zip(pos,neg))
    residual=sum(R[i] for i in spare)
    dr=[a-b for a,b in zip(R,R[1:])]
    assert sum(map(abs,dr))<=2*len(x)
    assert matched==sum((p-u)*r for p,u,r in zip(P[1:],U[1:],dr))
    assert residual==T*T+sum(u*r for u,r in zip(U[1:],dr))
    assert W==matched+residual
    if n<=2000:
        assert W==sum(v*w*(1+int(3*n*n<2*d*e<=4*n*n)) for d,v in zip(V,x) for e,w in zip(V,x))
    return T,len(pos),B,matched,residual,W

def check(n,mu):
    V=[d for d in range(n+1,isqrt(3*n*n)+1) if mu[d]]
    actual=audit(n,V,[mu[d] for d in V])
    lo=[d for d in V if 25*n<=20*d<=26*n]
    hi=[d for d in V if 33*n<=20*d<=34*n]
    m=min(len(lo),len(hi))
    plus,minus=set(lo[:m]),set(hi[:m])
    other=iter([1,-1]*len(V))
    control=audit(n,V,[1 if d in plus else -1 if d in minus else next(other) for d in V])
    assert control[0]<=1 and control[-1]>=m*m-2*len(V)
    print(n,len(V),*actual,m,control[2],control[-1],sep=',')

if __name__=='__main__':
    assert brute()>4000
    ns=[40,640,899,900,901,1000,2000,10000,50000,100000,184020,200000]
    mu=sieve(isqrt(3*max(ns)**2))
    print('n,sites,unmatched,pairs,min_peak,matched,residual,W,control_m,control_peak,control_W')
    for n in ns: check(n,mu)
