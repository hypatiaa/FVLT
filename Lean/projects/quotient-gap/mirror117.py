from math import gcd, isqrt
from collections import defaultdict
def mu(n):
    p,v=2,1
    while p*p<=n:
        if n%p==0:
            n//=p
            if n%p==0:return 0
            v=-v
        p+=1
    return -v if n>1 else v
def audit(n):
    V={a:mu(a) for a in range(n+1,isqrt(3*n*n)+1) if gcd(a,6)==1 and mu(a)}
    pairs=defaultdict(list)
    for a in V:
        for b in V:
            if a<=b:pairs[a*b].append((a,b))
    active=[p for p in pairs if 3*n*n<2*p<4*n*n]
    same=opp=found=0
    seen={}
    collision=None
    for p in active:
        q=4*n*n-p
        if q not in pairs:continue
        found+=1
        for a,b in pairs[p]:
            for c,d in pairs[q]:
                assert {a,b}.isdisjoint({c,d})
                s=V[a]*V[b]*V[c]*V[d]
                same+=s==1
                opp+=s==-1
                if s==-1 and len({a,b,c,d})==4:
                    for x in (a,b,c,d):
                        if x in seen and seen[x][0]!=p and collision is None:
                            collision=(x,seen[x],(p,a,b,c,d))
                        seen[x]=(p,a,b,c,d)
    print(n,len(V),len(active),found,same,opp,collision)
for n in (899,900,901):audit(n)
