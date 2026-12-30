"""Exact mod-5 replay of the viewer and a proposed pairing projection."""
from itertools import product, permutations, combinations
from collections import Counter
from math import prod

P = (2,3,5,7,11,13)
def point(x,y):
    return P[0 if y%5==0 else 1+x*pow(y,-1,5)%5]

faces=set()
for a,b,c,d in product(range(5),repeat=4):
    if (a*d-b*c)%5==1:
        t=(point(a,c),point(b,d),point(b-a,d-c))
        faces.add(min(t,t[1:]+t[:1],t[2:]+t[:2]))
counts=Counter(map(prod,faces))
assert len(faces)==20 and set(counts.values())=={2}
assert all(30030//d not in counts for d in counts)
assert set(counts)|{30030//d for d in counts}==set(map(prod,combinations(P,3)))
def image(d,M):
    return prod(q**sum(d%p==0 for p in pair) for q,pair in zip(P[:3],M))
M0=tuple(zip(P[:3],P[3:]))
print('labels', sorted((d,image(d,M0)) for d in counts))
def match(p):
    return tuple(sorted(tuple(sorted(pair)) for pair in zip(p[:3],p[3:])))
ms=set(map(match,permutations(P)))
bad=[]
for M in sorted(ms):
    h=Counter(image(d,M) for d in counts)
    assert all(image(d,M)*image(30030//d,M)==900 for d in counts)
    assert h[30]==4
    if len(h)==4:
        bad.append(M)
        assert sorted(h.values())==[2,2,2,4]
    else:
        assert set(h)=={12,18,20,30,45,50,75}
assert len(ms)==15 and len(bad)==5 and M0 not in bad
assert Counter(pair for m in bad for pair in m)==Counter(combinations(P,2))
print('exceptional pentad',bad)

"""Finite pentad incidence and q=2 signed hidden-coordinate audit."""
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
labels=counts
edges=[]
for M in bad:
    for j in sorted(set(image(d,M) for d in labels)-{30}):
        a,b=sorted(d for d in labels if image(d,M)==j)
        edges.append((a,b))
assert len(set(edges))==15
for C in [(30,78,273,455,70),(154,231,165,715,286)]:
    assert all(tuple(sorted(pair)) in edges for pair in zip(C,C[1:]+C[:1]))
matches=[m for m in combinations(edges,5) if len(set(sum(m,())))==10]
assert len(matches)==6
assert all(len(set(edges.index(e)//3 for e in m))==5 for m in matches)
# Seat relabeling, independent of any observed value. One anchor per triple.
n=40000000
Q=(337,349,373,397,409,421)
A=(41001695,41004215,41004635,41007155,41008415,41012615,41013035,41013455,41014295,41017235)
def prime(p):return p>1 and all(p%i for i in range(2,isqrt(p)+1))
values={}
used=set()
for t,d in zip(sorted(labels),A):
    left=(5,7,d//35)
    right=tuple(q for p,q in zip(P,Q) if t%p==0)
    for triple in [left,right]:
        assert len(set(triple))==len(triple)==3 and all(map(prime,triple))
    e=prod(right)
    assert prod(left)==d and n<d<e and e*e<=3*n*n
    assert d%12==11 and e%12==1
    assert d not in used and e not in used
    used.update([d,e])
    b=int(3*n*n<2*d*e<=4*n*n)
    values[t]=(-1)**(len(left)+len(right))*(1+b)*(0,1,1,0,-1,-1)[((e-d)//2)%6]
    print(t,d,e,values[t])
assert len(used)==20
for m in matches:
    cells=[values[a]+values[b] for a,b in m]
    assert min(cells)>0
    print(m,cells,sum(cells))
