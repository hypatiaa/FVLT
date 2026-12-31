"""Exact signed permutations and integer product addresses. No floating phases."""
from math import gcd, isqrt
from collections import Counter
I=(1,2,3)
def R(v):
    x,y,z=v
    return z,x,y
def S(v):
    x,y,z=v
    return -z,-x,y
group={I}
while True:
    nxt=group|{f(v) for f in (R,S) for v in group}
    if nxt==group:break
    group=nxt
assert len(group)==12 and R(S(I))!=S(R(I))
normal={g for g in group if all(i>0 for i in g) or all(i<0 for i in g)}
assert normal=={I,R(I),R(R(I))}
print('actions',len(group),'plane stabilizer',sorted(normal))
def mobius(a):
    r=1
    for d in range(2,isqrt(a)+1):
        if a%d==0:
            a//=d
            if a%d==0:return 0
            r=-r
    return -r if a>1 else r
for n in [899,900,901,1800]:
    V={a:mobius(a) for a in range(n+1,isqrt(3*n*n)+1) if gcd(a,6)==1 and mobius(a)}
    D=2*n*n
    weights=Counter()
    for a in V:
        for b in V:
            p=a*b
            assert (6*p)%D!=0
            weights[p]+=V[a]*V[b]*(1+int(3*n*n<2*p<2*D))
    inv={p%D:p for p in weights}
    assert len(inv)==len(weights)
    seen=set()
    sizes=Counter()
    for p in sorted(weights):
        if p in seen:continue
        block={inv[(p+j*D//3)%D] for j in range(3) if (j*D)%3==0 and (p+j*D//3)%D in inv}
        assert not block.intersection(seen)
        seen.update(block)
        sizes[len(block)]+=1
    assert seen==set(weights)
    print(n,len(V),len(weights),[sizes[i] for i in (1,2,3)],sum(weights.values()))
