"""Integer test for cofactor visibility, Python 3. No floating logarithms."""
from math import isqrt,gcd
limit=125000
N=isqrt(3*(limit+1)**2)
mu=[1]*(N+1)
prime=[True]*(N+1)
for p in range(2,N+1):
    if not prime[p]:continue
    for i in range(p,N+1,p):
        mu[i]*=-1
        if i>p:prime[i]=False
    for i in range(p*p,N+1,p*p):mu[i]=0
for i in range(N+1):
    if gcd(i,6)>1:mu[i]=0

def survey(q):
    s=[0]*q
    count=0
    hi=1
    trials=0
    for t in range(1,limit+1):
        if t>1:
            s[t%q]-=mu[t]
            count-=abs(mu[t])
        for k in range(max(2,isqrt(3*t*t)),isqrt(3*(t+1)**2)+1):
            if k>hi:
                assert k==hi+1
                s[k%q]+=mu[k]
                count+=abs(mu[k])
                hi=k
            if count:
                trials+=1
                if not any(s):return t,k,count,trials
                if q==1:assert s[0]<0
    return None,trials
for q in (1,6,12,24,48,96):print(q,survey(q))

# Independent trial division on two integer lattice witnesses.
def mob(a):
    sign=1
    p=2
    while p*p<=a:
        if a%p==0:
            a//=p
            if a%p==0:return 0
            sign=-sign
        p+=1
    return sign if a==1 else -sign
p=2003
assert prime[p] and mob(p)==-1
for t,k in ((463,803),(1129,1957)):
    n=isqrt((k*p)**2//3)+1
    assert n//p==t and isqrt(3*n*n)//p==k
    C=[r for r in range(t+1,k+1) if mu[r]]
    for r in range(t+1,k+1):
        assert (mob(r*p) if gcd(r,6)==1 else 0)==-mu[r]
    print(n,p,t,k,len(C),sum(mu[r] for r in C))
    for q in (6,12):
        print(q,[(j,sum(mu[r] for r in C if r%q==j)) for j in range(q) if gcd(j,6)==1])
    from omegaLocal import levels
    from bisect import bisect_right
    w=levels(n)
    V=sorted(w)
    assert [a for a in V if a%p==0]==[p*r for r in C]
    def total(rev):
        F=[0]
        for a in V:
            F.append(F[-1]+(-1)**(w[a]+int(rev and a%p==0)))
        return F[-1],F[-1]**2+sum((F[i+1]-F[i])*(
            F[bisect_right(V,2*n*n//a)]-F[bisect_right(V,3*n*n//(2*a))])
            for i,a in enumerate(V))
    old,x=total(False)
    new,y=total(True)
    assert old==new
    print('mass W W_twisted difference',old,x,y,y-x)
