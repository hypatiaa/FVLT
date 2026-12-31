from math import gcd,isqrt
from collections import Counter, defaultdict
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
    out,inc={},{}
    W=diag=0
    for a in V:
        for b in V:
            term=V[a]*V[b]*(1+int(3*n*n<2*a*b<=4*n*n))
            W+=term
            if a==b:
                diag+=term
                continue
            g=gcd(a,b)
            u,v=a//g,b//g
            r=pow(-v,-1,u)
            s=(1+r*v)//u
            assert 0<r<u and 0<s<v and u*s-r*v==1
            p,q=(g,r,u),(g,s,v)
            assert p not in out and q not in inc
            out[p]=q
            inc[q]=p
    totals=[diag,0,0,0,0]
    counts=[len(V),0,0,0,0]
    buckets=defaultdict(Counter)
    for p,q in out.items():
        g,r,u=p
        a,b=g*u,g*q[2]
        h=b-a
        assert (p in inc)==(a-h in V)
        assert (q in out)==(b+h in V)
        chain=p in inc or q in out
        L,R=V.get(a-h,0),V.get(b+h,0)
        U,D=L+R,L-R
        assert U*U+D*D==2*((p in inc)+(q in out))
        E=(U*U+D*D)//2
        assert not E or h%6==0
        i=1 if h%6 else 2+E
        term=V[a]*V[b]*(1+int(3*n*n<2*a*b<=4*n*n))
        if h>0 and h%6==0: buckets[g,h][E]+=term
        totals[i]+=term
        counts[i]+=1
    assert sum(totals)==W and sum(counts)==len(V)**2
    assert counts[3]==2*sum(p not in inc and q in out for p,q in out.items())
    print(n,counts,totals,W)
    seen={}
    for k,t in sorted(buckets.items()):
        if len(t)<3: continue
        a,b,c=[t[i] for i in range(3)]
        contrast=a-c,b-c
        if contrast in seen and seen[contrast][1][2]!=c:
            print(seen[contrast],k,(a,b,c))
            break
        seen[contrast]=k,(a,b,c)
    return totals
for n in (40,900,2000):audit(n)
