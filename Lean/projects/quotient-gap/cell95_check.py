"""Exact integer control. The threshold is illustrative."""
def check(n,h):
    N=4*n
    assert 2*h<=n
    mu=[1]*(N+1)
    prime=[True]*(N+1)
    for p in range(2,N+1):
        if prime[p]:
            for m in range(p,N+1,p):
                prime[m]=False
                mu[m]*=-1
            for m in range(p*p,N+1,p*p):
                mu[m]=0
    failures=[]
    for r in (1,5):
        data=[mu[m] if n<m and m%6==r else 0 for m in range(1,N+1)]
        bad=set()
        for t in range(N):
            v=sum(data[(t+j)%N] for j in range(h))
            w=sum(mu[m] for m in range(max(n,t)+1,min(N,t+h)+1) if m%6==r)
            assert v==w
            if 16*abs(v)>h:
                assert 2*t>=n
                bad.add(t)
        failures.append(bad)
    a,b=failures
    assert len(a|b)==len(a)+len(b)-len(a&b)
    print(n,h,len(a),len(b),len(a&b),len(a|b),sep=',')

print('n,h,class1,class5,both,distinct')
for n in (31,32,899,900,901,10000):
    for h in sorted({1,min(n//2,32),min(n//2,64)}):
        check(n,h)
