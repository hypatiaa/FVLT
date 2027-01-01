from itertools import product,combinations
from collections import defaultdict,Counter
from math import prod
def d(v): return prod(p**e for p,e in zip((2,3,5),v))
def sub(u,v): return tuple(a-b for a,b in zip(u,v))
def key(v):
    a,b,c=v
    return sum(v),(b-c)%3
def comb(m,n): return -2*m+n,m-2*n,m+n
for v in product(range(-16,17),repeat=3):
    a,b,c=v
    n=(c-b)//3
    assert (key(v)==(0,0))==(comb(c-n,n)==v)
V=list(product(range(5),range(3),range(2)))
moves={comb(i,j) for i,j in ((1,0),(-1,0),(0,1),(0,-1))}
for u,v in combinations(V,2):
    assert (key(u)==key(v))==(sub(u,v) in moves)
for name,f in [('line',lambda a,b,c:0),('C3',lambda a,b,c:(b-c)%3),
               ('C4 inverse marks',lambda a,b,c:(b-c)%4),
               ('C2 x C2',lambda a,b,c:(b%2,c%2)),
               ('six phases',lambda a,b,c:(b-c)%3)]:
    groups=defaultdict(list)
    for v in V: groups[sum(v)%(2 if name=='six phases' else 8),f(*v)].append(d(v))
    print(name,len(groups),dict(sorted(Counter(map(len,groups.values())).items())))
    if name=='C3':
        assert len(groups)==20
        print(sorted(sorted(g) for g in groups.values() if len(g)>1))
assert key((1,1,0))==key((0,0,2))
assert (1,1,-2) not in moves
for B in [(2,2,3),(5,3,3)]:
    assert sorted(d(v) for v in product(*map(range,B)) if key(v)==(2,1))==[6,25]
# In Z[z]/(1+z+z^2), coordinates of 1,z,z²
x=y=0
for v in V:
    r,j=key(v)
    i,k=[(1,0),(0,1),(-1,-1)][j]
    x+=(-1)**r*i
    y+=(-1)**r*k
    a,b,c=v
    assert (j+c)%3==b and r-(j+c)%3-c==a
assert (x,y,x*x-x*y+y*y)==(2,-2,12)
print('phase sum = 2 - 2z, norm squared 12')
print('PASS')
