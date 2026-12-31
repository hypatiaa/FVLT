from math import gcd,isqrt
from collections import Counter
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
    lengths=Counter()
    signed=diag
    for p in out.keys()-inc.keys():
        seq=[p[0]*p[2]]
        while p in out:
            p=out[p]
            a,b=seq[-1],p[0]*p[2]
            seq.append(b)
            signed+=V[a]*V[b]*(1+int(3*n*n<2*a*b<=4*n*n))
        assert len(set(b-a for a,b in zip(seq,seq[1:])))==1
        lengths[len(seq)-1]+=1
    assert signed==W and sum(k*t for k,t in lengths.items())==len(out)==len(V)*(len(V)-1)
    if n==900:
        assert out[1,150,901]==(1,151,907) and out[1,151,907]==(1,152,913)
        print([V[i] for i in (901,907,913)])
    print(n,len(V),len(out),len(out.keys()|inc.keys()),sum(lengths.values()),max(lengths),diag,W)
for n in (40,900,2000):audit(n)
