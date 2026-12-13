"""Exact integers, exhaustive in X/m for the fixed 5005 cube. No dependencies."""
from itertools import product
from math import prod
from collections import Counter
D=[prod(p for i,p in enumerate((5,7,11,13)) if v>>i&1) for v in range(16)]
sign=[(-1)**i.bit_count() for i in range(16)]
Z=[[int(y%x==0) for y in D] for x in D]
U=[[Z[i][j]*sign[i]*sign[j] for j in range(16)] for i in range(16)]
def mul(a,b):
    cols=list(zip(*b))
    return [[sum(x*y for x,y in zip(r,c)) for c in cols] for r in a]
def add(*ts):
    return [[sum(k*a[i][j] for k,a in ts) for j in range(16)] for i in range(16)]
def fast_inv(a,b,n):
    return [[-x if D[i]*b**n<=D[j] else 0 for j,x in enumerate(r)] for i,r in enumerate(a)]
I=[[int(i==j) for i in range(16)] for j in range(16)]
assert mul(U,Z)==mul(Z,U)==I
# All thresholds are integers and clipping is left-closed in y=X/m.
regions=sorted({0,*D,*(2*d for d in D)})
masks={tuple(i for i,d in enumerate(D) if d<=y<2*d):y for y in regions}
print(len(regions),'regions including tails,',len(masks)-1,'different nonempty masks')
for b in range(2,18):
    counts=Counter()
    for mask,y in masks.items():
        if not mask: continue
        M=mul(U,[r if i in mask else [0]*16 for i,r in enumerate(Z)])
        s=M[0][-1]
        assert mul(M,M)==M and s==sum(sign[i] for i in mask) and abs(s)==len(mask)
        w1=fast_inv(M,b,1)
        w2=fast_inv(add((1,M),(2,mul(w1,M))),b,2)
        r3=add((1,M),(3,mul(w1,M)),(3,mul(w2,M)))
        w3=fast_inv(r3,b,3)
        a=mul(w2,add((6,M),(-3,I)))[0][-1]
        c=2*w3[0][-1]
        assert a+c==s
        if b==2: assert r3==M and (a,c)==(3*s,-2*s)
        counts['strict_abs_loss' if abs(a)+abs(c)>abs(s) else 'equal']+=1
        counts['3,-2']+=int((a,c)==(3*s,-2*s))
        counts['1,0']+=int((a,c)==(s,0))
        if b==2 and mask==(1,2): print('5,7 mask (unsigned cofactor):',s,a,c)
    print(b,dict(counts))
