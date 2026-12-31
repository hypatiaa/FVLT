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
    totals=[diag,0,0,0]
    counts=[len(V),0,0,0]
    masked=0
    collisions=defaultdict(dict)
    groups=defaultdict(Counter)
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
        masked+=int(chain and U==0)
        if n==900 and (a,b) in [(937,949),(967,979)]:
            print(a,b,g,h,a%6,V[a],V[b],1+int(3*n*n<2*a*b<=4*n*n),L,R,U,D)
        assert not chain or h%6==0
        i=3 if chain else 1 if h%6 else 2
        term=V[a]*V[b]*(1+int(3*n*n<2*a*b<=4*n*n))
        if i in (2,3) and h>0 and n<a-h and b+h<=isqrt(3*n*n):
            collisions[g,h,a%6,V[a],V[b],abs(term)][i]=(a,b)
        totals[i]+=term
        counts[i]+=1
        for j,k in enumerate([g,abs(h),(g,abs(h))]):
            groups[j][k]+=term
    assert sum(totals)==W
    both=[(key,d) for key,d in collisions.items() if len(d)==2]
    if both: print(min(both))
    print(n,counts,totals,W,masked)
    print('absolute group sums', [sum(map(abs,v.values())) for v in groups.values()])
for n in (40,900,2000):audit(n)
