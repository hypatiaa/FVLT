"""Integer comparison at h=32, H=128. All reported energies scaled by H squared."""
h,H=32,128
S=(1,5,7,11,13)
def check(n):
    N=4*n+H
    mu=[1]*(N+1)
    prime=[True]*(N+1)
    for d in range(2,N+1):
        if prime[d]:
            for t in range(d,N+1,d):
                prime[t]=False
                mu[t]*=-1
            for t in range(d*d,N+1,d*d):
                mu[t]=0
    def prefix(f):
        p=[0]
        for t in range(1,N+1):p.append(p[-1]+f(t))
        return p
    def diff(p,t):
        return H*(p[t+h]-p[t])-h*(p[t+H]-p[t])
    for r in (1,5):
        u=prefix(lambda t:mu[t]*(t%6==r))
        parts=[prefix(lambda t: int(t%d==0 and t%6==r)) for d in S]
        total=rest=peak=0
        for t in range(n,2*n):
            x=diff(u,t)
            y=sum(mu[d]*diff(p,t) for d,p in zip(S,parts))
            assert abs(y)<=12*H*len(S)
            assert x*x<=2*(x-y)**2+288*(H*len(S))**2
            total+=x*x
            rest+=(x-y)**2
            peak=max(peak,abs(y))
        print(n,r,total,rest,peak,sep=',')
print('n,r,H2_total,H2_rest,H_peak')
for n in (899,900,901,10000):check(n)
