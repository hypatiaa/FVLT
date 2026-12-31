from math import isqrt, gcd, cos, fsum, log
def mu(d):
    p,s=2,1
    while p*p<=d:
        if d%p==0:
            d//=p
            if d%p==0:return 0
            s=-s
        p+=1
    return -s if d>1 else s
def sample(n):
    v=[(a,mu(a),log(a/n)/log(3)*n**(-0.25)) for a in range(n+1,isqrt(3*n*n)+1)
       if gcd(a,6)==1 and mu(a)]
    count=0
    def terms():
        nonlocal count
        for a,u,x in v:
            for b,w,y in v:
                k=1+int(3*n*n<2*a*b<=4*n*n)
                t=x+y
                assert t**4 <= (1+1e-12)/n
                s=u*w
                count+=int(s<0)
                yield k*s,k*s*cos(t),k*s*cos(2*t),k*cos(2*t),k*int(s<0)*cos(2*t)
    rows=list(terms())
    W=sum(r[0] for r in rows)
    A,B,D,opp=[fsum(r[i] for r in rows) for i in range(1,5)]
    good,bad=(4*A-B)/3,(4*A-D)/3
    assert abs(good-W)<=n/3 and abs(good-bad-2*opp/3)<1e-7
    print(n,len(v),count,W,*(round(x,7) for x in (A,B,good,bad)))
print("n sites opposite_ordered W R1 R2 corrected sign_squared")
for n in (40,100,300,640,899,900,901,2000):sample(n)
