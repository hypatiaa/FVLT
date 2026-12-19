"""All rooms of 900, two ways of assigning coordinates, and exhaustive F4 row probes."""
from itertools import product
from math import gcd,lcm,prod
from collections import Counter
import json,csv
# coordinate order (2,1),(2,2),(3,1),(3,2),(5,1),(5,2)
powers=(2,4,3,9,5,25)
rooms={d:tuple(i for i,q in enumerate(powers) if d%q==0) for d in range(1,901) if 900%d==0}
assert len(rooms)==len(set(rooms.values()))==27
for a,b in product(rooms,repeat=2):
    x,y=set(rooms[a]),set(rooms[b])
    assert x&y==set(rooms[gcd(a,b)]) and x|y==set(rooms[lcm(a,b)])
# F4 = F2[alpha]/(alpha^2 + alpha + 1); encode a+b alpha as a+2*b
def mul(x,y):
    a,b=x%2,x//2
    c,d=y%2,y//2
    return ((a*c+b*d)%2)+2*((a*d+b*c+b*d)%2)
def fr(x):return mul(x,x)
assert list(map(fr,range(4)))==[0,1,3,2]
def dot(x,y):
    z=0
    for i,j in zip(x,y):z^=mul(i,j)
    return z
results=Counter()
for t in product(range(4),repeat=6):
    u=tuple(map(fr,t))
    for d,I in rooms.items():
        r=int(any(t[i] for i in I))
        assert r==int(any(u[i] for i in I))
        results['room_row_tests']+=1
        results['changed_row_tests']+=int(t!=u)
# Exhaust all matrix entries on the 2-coordinate example, including rank 2.
def rank(A):
    (a,b),(c,d)=A
    if mul(a,d)!=mul(b,c):return 2
    return int(any([a,b,c,d]))
def image(A,v):return int(any(dot(t,v) for t in A))
lines=[(1,b) for b in range(4)]+[(0,1)]
mismatch={str(v):0 for v in lines}
for a,b,c,d in product(range(4),repeat=4):
    A=((a,b),(c,d));B=tuple(tuple(map(fr,t)) for t in A)
    assert rank(A)==rank(B)
    for v in lines:
        mismatch[str(v)]+=int(image(A,v)!=image(B,v))
        assert image(A,v)==image(B,tuple(map(fr,v)))
assert dot((2,1),(1,2))==0 and dot((3,1),(1,2))==1
vals=dict(rooms=len(rooms),lattice_tests=729,**results,matrices_2x2=256,lines_checked=5,disagreements_by_line=mismatch)
print(json.dumps(vals,indent=2))
with open('rooms.csv','w',newline='') as fp:
    w=csv.writer(fp);w.writerow(['room',*powers,'dimension'])
    for d,I in rooms.items():w.writerow([d,*[int(i in I) for i in range(6)],len(I)])
