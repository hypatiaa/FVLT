from math import gcd
from itertools import combinations
from collections import Counter
M=1000000
mu=[1]*(M+1)
pr=bytearray([1])*(M+1)
pr[0]=pr[1]=0
for p in range(2,M+1):
    if not pr[p]: continue
    for i in range(p,M+1,p):
        if i!=p:pr[i]=0
        mu[i]*=-1
    for i in range(p*p,M+1,p*p):mu[i]=0
def counts(n):
    if n<1 or gcd(n,6)!=1:return 0,0
    return pr[n],mu[n]+pr[n]
P=S=0
nonpos=[]
fail=[]
print("N P S PP mixed CC_high H V_squared")
def check(n,P,S):
    y=0
    while (y+1)**3<=n:y+=1
    A=[q for q in range(n//2+1,n+1) if gcd(q,6)==1 and mu[q]]
    diag=len(A)
    low=0
    for b in range(2,y+1):
        for a in range(b//2+1,b):
            if gcd(a,b)>1:continue
            for d in range(n//(2*a)+1,n//b+1):
                if gcd(a*b*d,6)==1:
                    assert not pr[a*d] and not pr[b*d]
                    low+=2*mu[a*d]*mu[b*d]
    H=(S-P)**2-diag-low
    pp=P*(P-1)
    mixed=-2*P*S
    cc=H-pp-mixed
    if n<=16200:
        direct=Counter()
        for a,b in combinations(A,2):
            if b//gcd(a,b)>y:direct[pr[a]+pr[b]]+=2*mu[a]*mu[b]
        assert [direct[i] for i in (2,1,0)]==[pp,mixed,cc]
    print(n,P,S,pp,mixed,cc,H,(S-P)**2)
for n in range(1,M+1):
    p,s=counts(n)
    P+=p
    S+=s
    if n%2==0:
        p,s=counts(n//2)
        P-=p
        S-=s
    if n>=35 and S<=0:nonpos.append(n)
    if n>=35 and 2*S<P-1:fail.append(n)
    if n in (202,203,900,2700,8100,16200,24000,50000,100000,1000000):
        check(n,P,S)
print('nonpositive from 35',len(nonpos),nonpos[-10:])
print('failed prime offset',len(fail),fail[-10:])

