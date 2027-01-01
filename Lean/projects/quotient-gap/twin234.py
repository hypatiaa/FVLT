"""Finite audit of smoothing the reduced kernel. Integer arithmetic, Python 3."""
from math import gcd,isqrt
from random import Random
from collections import defaultdict
S=10**6
print('X,L,b,u,R,T,H,mode,direct,gcdTail,small,smoothed,shiftBudget,schurBudget')
def run(h,T,H):
    X=h**3;end=isqrt(3*X*X);L=1<<((h*h).bit_length()-2)
    for b in [X+L,end-L//3]:
        u=min(L,end-b)
        R=b*T//(2*L)
        N=2*R+T+H
        mu=[1]*(N+1);a=[1]*(N+1);d=[1]*(N+1)
        for p in range(2,N+1):
            if d[p]!=1:continue
            for n in range(p,N+1,p):
                a[n]*=p;d[n]*=p+1
                mu[n]*=-1
                if p<=3 or n%(p*p)==0:mu[n]=0
        w=[mu[i]*(S*a[i]//d[i]) for i in range(N+1)]
        g=w.copy()
        pos=[i for i in range(1,N+1) if w[i]]
        signs=[mu[i] for i in pos];Random(X+b+T).shuffle(signs)
        for i,z in zip(pos,signs):g[i]=z*abs(w[i])
        K={}
        for r in range(R,2*R):
            for s in range(r+1,r+T+1):
                v=min(b*s,(b+u)*r)-max((b-L)*s,b*r)
                if v>0:K[r,s]=S*v//(r*s)
        rows=defaultdict(int);cols=defaultdict(int)
        for (r,s),v in K.items():rows[r]+=v;cols[s]+=v
        D=max([0,*rows.values(),*cols.values()])
        assert D<=S*T*L//R
        for axis in [0,1]:
            support=set(K)
            for r,s in K:support.add((r+1,s) if axis==0 else (r,s+1))
            var=defaultdict(int)
            for r,s in support:
                prev=(r-1,s) if axis==0 else (r,s-1)
                var[(r,s)[1-axis]]+=abs(K.get((r,s),0)-K.get(prev,0))
            assert max(var.values(),default=0)<=2*(S*L//R)
        for mode,W in [('actual',w),('shuffle',g)]:
            direct=sum(v*W[r]*W[s] for (r,s),v in K.items() if gcd(r,s)==1)
            small=tail=smoothed=shift=schur=0
            for q in range(1,T+1):
                if not mu[q]:continue
                raw=sum(v*W[r]*W[s] for (r,s),v in K.items() if r%q==s%q==0)
                if q>7:tail+=mu[q]*raw;continue
                small+=mu[q]*raw
                M=[sum(W[i] for i in range(n+1,n+H+1) if i%q==0) for n in range(N-H+1)]
                val=sum(v*M[r]*M[s] for (r,s),v in K.items())
                cost=D*sum(x*x for x in M[R:2*R+T])
                assert abs(val)<=cost
                # Direct variation bound for all H^2 forward shifts.
                fee=(2*(S*L//R))*(N//q)*S*S*H*H*(H+1)
                assert abs(val-H*H*raw)<=fee
                smoothed+=mu[q]*val;shift+=fee;schur+=cost
            assert small+tail==direct
            print(X,L,b,u,R,T,H,mode,direct,tail,small,smoothed,shift,schur,sep=',')
for h in [16,32,64]:
    for T,H in [(12,2),(24,4)]:run(h,T,H)
