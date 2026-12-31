from math import isqrt,gcd
from collections import Counter
def audit(n):
    m=isqrt(3*n*n)
    mu=[1]*(m+1)
    primes=set(range(2,m+1))
    for p in range(2,m+1):
        if p not in primes: continue
        for k in range(p,m+1,p):
            primes.discard(k)
            mu[k]=0 if k%(p*p)==0 else -mu[k]
    V=[i for i in range(n+1,m+1) if gcd(i,6)==1 and mu[i]]
    S=Counter()
    for a in V:
        for b in V:S[a*b]+=mu[a]*mu[b]
    active={p for p in S if 3*n*n<2*p<4*n*n}
    ok={p for p in active if gcd(4*n*n-p,6)==1}
    assert ok=={p for p in active if n%3==0 or p%6==5}
    found={p for p in active if 4*n*n-p in S}
    assert found<=ok
    return len(active),len(ok),len(found),sum(S[p] for p in active-ok),sum(S.values())+sum(S[p] for p in active)
rows={n:audit(n) for n in range(749,1052)}
print('n active eligible present blocked_signed_bonus W')
for n in (899,900,901):print(n,*rows[n])
for offset in (-1,0,1):
    a,b,c=[sum(t) for t in list(zip(*(rows[n+offset] for n in range(750,1051,3))))[:3]]
    print(offset,a,b,c,c/b)
