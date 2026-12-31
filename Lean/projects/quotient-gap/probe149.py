"""Run beside omegaLocal.py. Alternate q measurements never add budgets."""
from omegaLocal import levels
from math import isqrt
from bisect import bisect_right
def test(n):
    w=levels(n)
    V=sorted(w)
    s={a:(-1)**w[a] for a in V}
    F=[0]
    for a in V:F.append(F[-1]+s[a])
    l=3*n*n//2
    u=2*n*n
    def row(a):
        return F[-1]+F[bisect_right(V,u//a)]-F[bisect_right(V,l//a)]
    def K(a,b):return 1+int(l<a*b<=u)
    W=sum(s[a]*row(a) for a in V)
    H=isqrt(n)
    def candidates(t,q):
        z=isqrt(t)
        ans={}
        for h in range(q,H+1,q):
            for a in range(z+1-h,z+1):
                b=a+h
                if a not in s or s[a]!=-s.get(b,0):continue
                d=K(a,a)+K(b,b)-2*K(a,b)
                if abs(d)!=1 or d in ans:continue
                ans[d]=(a,b)
            if len(ans)==2:break
        return ans
    for q in (6,12,24,48,96):
        L,U=candidates(l,q),candidates(u,q)
        if 1 not in L or -1 not in U:
            print(n,q,'missing',1 not in L,-1 not in U)
            continue
        a,b=L[1]
        c,d=U[-1]
        assert len({a,b,c,d})==4 and all(K(i,j)==2 for i in (a,b) for j in (c,d))
        x=s[a]*(row(a)-row(b))
        y=s[c]*(row(c)-row(d))
        assert abs(x)<=4*(b-a) and abs(y)<=4*(d-c)
        assert W==sum(s[i]*row(i) for i in V if i not in (a,b,c,d))+x+y
        keep={i for i in V if K(i,a)!=K(i,b) or K(i,c)!=K(i,d)}|{a,b,c,d}
        assert len(keep)<=4+4*(b-a+d-c)
        E=sorted(i for i in keep if s[i]<0)
        def plusrow(t):
            return (len(V)+bisect_right(V,u//t)-bisect_right(V,l//t)
                -2*(len(E)+bisect_right(E,u//t)-bisect_right(E,l//t)))
        total=sum(plusrow(i) for i in V)-2*sum(plusrow(i) for i in E)
        assert total>=(len(V)-len(E))**2-4*len(E)*(len(V)-len(E))
        assert plusrow(a)-plusrow(b)==row(a)-row(b)
        assert plusrow(c)-plusrow(d)==row(c)-row(d)
        print(n,q,len(keep),total,a,b,c,d,x,y,W,W-x*x,-W-y*y)
for n in (10000,100000,1000000):test(n)
