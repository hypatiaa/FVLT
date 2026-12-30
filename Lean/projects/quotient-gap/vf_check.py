"""Run python vf_check.py > vf.csv. All sums use integer endpoints."""
from bisect import bisect_right
from math import gcd,isqrt
from collections import deque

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

def match(V,edges,mu):
    L=[d for d in V if mu[d]==1]
    adj={x:[] for x in L}
    mate={}
    for a,b in edges:
        x,y=(a,b) if mu[a]==1 else (b,a)
        assert mu[x]==1 and mu[y]==-1
        adj[x].append(y)
    def search(starts,certificate=False):
        seen=set(starts)
        q=deque(starts)
        pred={}
        while q:
            x=q.popleft()
            for y in adj[x]:
                if y in pred: continue
                pred[y]=x
                if y not in mate:
                    while True:
                        x=pred[y]
                        old=mate.get(x)
                        mate[x],mate[y]=y,x
                        if old is None: return
                        y=old
                z=mate[y]
                if z not in seen:
                    seen.add(z)
                    q.append(z)
        if certificate: return (set(L)-seen)|set(pred)
    for x in L:
        if x not in mate: search([x])
    cover=search([x for x in L if x not in mate],True)
    assert cover is not None and len(cover)*2==len(mate)
    assert all(a in cover or b in cover for a,b in edges)
    M=[(x,y) for x,y in mate.items() if x<y]
    assert len({d for pair in M for d in pair})==2*len(M)==len(mate)
    assert set(M)<=set(edges)
    return M

def check(n,mu):
    H=isqrt(3*n*n)
    V=[d for d in range(n+1,H+1) if mu[d]]
    E=[]
    N=[]
    for g in range(1,(H-n)//2+1):
        if not mu[g]: continue
        for m in range(6*((n//g+1)//6+1),H//g,6):
            a,b=g*(m-1),g*(m+1)
            if not mu[a]*mu[b]: continue
            assert n<a<b<=H and gcd(a,b)==g and (a+b)%12==0
            if mu[a]==mu[b]: continue
            E.append((a,b))
            if isqrt(m)**2==m: N.append((a,b))
    if n<=2000:
        assert set(E)=={(a,b) for a in V for b in V if a<b and
          b-a==2*gcd(a,b) and (a//gcd(a,b)+1)%6==0 and mu[a]!=mu[b]}
    M=match(V,E,mu)
    used={d for pair in M for d in pair}
    pre=[0]
    for d in V: pre.append(pre[-1]+mu[d])
    def R(i):
        return pre[-1]+pre[bisect_right(V,2*n*n//i)]-pre[bisect_right(V,3*n*n//(2*i))]
    w=sum(mu[d]*R(d) for d in V)
    left=sum(mu[d]*R(d) for d in V if d not in used)
    delta=[0]*(H+1)
    for a,b in M:
        delta[a]+=mu[a]
        delta[b]-=mu[a]
    f=peak=net=variation=0
    r=R(n+1)
    for i in range(n+1,H):
        f+=delta[i]
        peak=max(peak,abs(f))
        s=R(i+1)
        variation+=abs(r-s)
        net+=f*(r-s)
        r=s
    assert f+delta[H]==0 and left+net==w and variation<=2*len(V)
    assert abs(net)<=peak*variation
    if n<=2000:
        # Independent reconstruction from the mediant and dilation.
        seen={}
        full=sum(1+int(3*n*n<2*d*d<=4*n*n) for d in V)
        for i,d in enumerate(V):
            for e in V[i+1:]:
                g=gcd(d,e)
                a,b=d//g,e//g
                q=a+b
                t=pow(a,-1,q)
                u=(a*t-1)//q
                v=t-u
                assert a*v-b*u==1 and 0<=u<a and 0<v<=b
                assert pow(t,-1,q)==a
                used_here=seen.setdefault(g*q,set())
                assert d not in used_here and e not in used_here
                used_here.update((d,e))
                z=g*g*(q*q-(b-a)**2)
                assert z==4*d*e and mu[a]*mu[b]==mu[d]*mu[e]
                full+=2*mu[a]*mu[b]*(1+int(6*n*n<z<=8*n*n))
        assert full==w
    print(n,len(V),len(N),len(match(V,N,mu)),len(E),len(M),len(V)-len(used),
          sum(b-a for a,b in M),peak,net,left,w,sep=',')

if __name__=='__main__':
    ns=[40,640,899,900,901,1000,2000,10000,50000,100000,184020,200000]
    mu=sieve(isqrt(3*max(ns)**2))
    print('n,sites,nested_opposite,nested_max,all_opposite,all_max,unused,gap_sum,peak_signed,paired,residual,W')
    for n in ns: check(n,mu)
