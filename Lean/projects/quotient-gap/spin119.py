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
    pairs={}
    S=Counter()
    for a in V:
        for b in V:
            p=a*b
            if a<=b:pairs.setdefault(p,[]).append((a,b))
            S[p]+=mu[a]*mu[b]*(1+int(3*n*n<2*p<=4*n*n))
    assert set(S)==set(pairs)
    groups={}
    for p in pairs:groups.setdefault((3*p)%(2*n*n),[]).append(p)
    triples=[sorted(g) for g in groups.values() if len(g)==3]
    hits=Counter()
    zero=scalar=0
    for g in triples:
        x,y,z=g
        assert 3*(z-y)==3*(y-x)==2*n*n
        sites=[{k for pair in pairs[p] for k in pair} for p in g]
        assert sum(map(len,sites))==len(set.union(*sites))
        hits.update(set.union(*sites))
        zero+=S[x]==S[y]==S[z]
        scalar+=sum(S[p] for p in g)
    print(n,len(V),len(S),sorted(Counter(map(len,groups.values())).items()),zero,scalar,sum(S.values()),max(hits.values(),default=0))
    if n in (900,1800):
        for g in triples:
            if n==900 or len(set(S[p] for p in g))==1:
                print([(p,pairs[p],S[p]) for p in g])
        if hits:
            a=hits.most_common(1)[0][0]
            print(a,[g for g in triples if any(a in pair for p in g for pair in pairs[p])][:2])
for n in (899,900,901,1800):audit(n)
