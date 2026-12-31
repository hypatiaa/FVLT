from fractions import Fraction
from math import lcm
a,b=900,1800
D=lcm(*range(a+1,b+1))
def mu(n):
    p,v=2,1
    while p*p<=n:
        if n%p==0:
            n//=p
            if n%p==0:return 0
            v=-v
        p+=1
    return -v if n>1 else v
z={n:mu(n)*(D//n) for n in range(a+1,b+1)}
def cells(m,r=None):
    t={}
    for n,w in z.items():
        if r is None or n%6==r:
            t[n%m]=t.get(n%m,0)+w
    return t
# m >= b-a has at most one site per cell.
E,m,c=max((abs(v),m,c) for m in range(1,b-a+1) for c,v in cells(m).items())
print('max',m,c,Fraction(E,D),float(Fraction(E,D)))
for r in (1,5):
    H=[sum(v*v for v in cells(6*2**j,r).values()) for j in range(9)]
    assert H[-1]==sum(w*w for n,w in z.items() if n%6==r)
    assert max(H)<=D*E
    S=[x-y for x,y in zip(H,H[1:])]
    assert sum(S)==H[0]-H[-1]
    print('lane',r,'signed, absolute, largest contiguous absolute')
    print(*(float(Fraction(v,D*D)) for v in [sum(S),sum(map(abs,S)),max(H)-min(H)]))
    for j,v in enumerate(S):print(6*2**j,float(Fraction(v,D*D)))
