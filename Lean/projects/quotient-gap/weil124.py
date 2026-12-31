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
    def measure(s):
        pos=neg=0
        for a in s:
            for b in s:
                v=1+int(3*n*n<2*a*b<=4*n*n)
                if V[a]*V[b]>0:pos+=v
                else:neg+=v
        W=pos-neg
        B=pos+neg
        assert 2*pos==B+W and 2*neg==B-W
        return B,W
    low=[a for a in V if 20*n<20*a<=22*n and V[a]==1]
    mid=[a for a in V if 25*n<=20*a<=27*n and V[a]==-1]
    high=[a for a in V if 30*n<=20*a<=32*n and V[a]==-1]
    r=min(len(low)//2,len(mid),len(high))
    p=low[:r]+mid[:r]
    q=low[r:2*r]+high[:r]
    assert len(set(p+q))==4*r and sum(V[a] for a in p)==sum(V[a] for a in q)==0
    assert measure(p)==(5*r*r,r*r) and measure(q)==(6*r*r,-2*r*r)
    print(n,len(V),*measure(V),r,measure(p)[1],measure(q)[1])
    if n==900:print(p,q)
for n in (899,900,901,1800,3600,7200):audit(n)
