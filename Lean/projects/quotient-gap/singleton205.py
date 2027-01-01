"""Replay after sibling204.py. Run python singleton205.py > singleton205.csv."""
from math import gcd
import csv,sys
from pathlib import Path
from sympy import mobius, nextprime
w=csv.writer(sys.stdout,lineterminator='\n')
w.writerow('kind n start_exclusive length D b x y real_x real_y Ysum'.split())
seen=set()
def check(kind,n,a,L):
    lim=L*L//(1540*n)
    D=1<<(lim.bit_length()-1) if lim else 0
    assert (kind=='grid')==bool(D)
    for b in range(1,max(1,D)+1):
        if gcd(b,2310)!=1 or not mobius(b): continue
        def first(d):
            p=int(nextprime(max(a//d,385*D if D else 11)))
            assert p<2**64
            return p*d if p*d<=a+L else 0
        x,y=first(35*b),first(385*b)
        if not (x and y):
            w.writerow([kind,n,a,L,D,b,x,y,'','',''])
            continue
        for z in [x,y]:
            assert (n,z) not in seen and a<z<=a+L and gcd(z,6)==1
            seen.add((n,z))
        u,v=-int(mobius(b)),int(mobius(b))
        assert u+v==0
        if not D:assert mobius(x)==u and mobius(y)==v
        Y=lambda z:1 if z%6==1 else -1
        w.writerow([kind,n,a,L,D,b,x,y,u,v,u*Y(x)+v*Y(y)])
for row in csv.DictReader(Path(__file__).with_name('sibling204.csv').open()):
    L=int(row['length'])
    check('run',int(row['n']),int(row['end'])-L,L)
for h in (10000,100000,1000000):
    n=h**3
    for j in range(3):
        L=h*h-1
        check('grid',n,n+j*L,L)
