"""Exact illustrative signed averages. No asymptotic inference."""
from math import gcd,isqrt
from fractions import Fraction
def test(N,H):
    top=isqrt(3*(N+H)**2)
    f=[1]*(top+1)
    for p in range(2,top+1):
        if f[p]!=1 or any(p%d==0 for d in range(2,isqrt(p)+1)):continue
        for i in range(p,top+1,p): f[i]*=-1
        for i in range(p*p,top+1,p*p):f[i]=0
    S=[0]
    for i in range(1,top+1):
        if gcd(i,6)>1:f[i]=0
        S.append(S[-1]+f[i])
    def W(n):
        b=isqrt(3*n*n)
        v=(S[b]-S[n])**2
        for x in range(n+1,b+1):
            v+=f[x]*(S[min(b,2*n*n//x)]-S[max(n,3*n*n//(2*x))])
        if n<100:
            assert v==sum(f[x]*f[y]*(1+(3*n*n<2*x*y<=4*n*n)) for x in range(n+1,b+1) for y in range(n+1,b+1))
        return v
    vs=list(map(W,range(N,N+H)))
    jump=max(abs(v-w) for v,w in zip(vs,vs[1:]))
    avg=Fraction(sum(vs),H)
    small=min(map(abs,vs))
    assert small<=max(abs(avg),jump)
    print(N,H,avg,Fraction(sum(map(abs,vs)),H),small,max(map(abs,vs)),jump)
for n,h in [(40,40),(900,100),(5000,500),(20000,500)]:test(n,h)
