"""Exact rational checks of the shell budget and moving-window endpoints."""
from fractions import Fraction as Q
from pathlib import Path
import csv

def check():
    total=Q(1)
    for j in range(21):
        if j:
            total+=Q(2**(j-1),4**(j-1))
        assert total==3-Q(2,2**j)
        yield 'shell envelope',j,total,3
    X=64
    a={n:((n%7)-3) for n in range(1,3*X+1)}
    def G(x):
        return sum(v for n,v in a.items() if n<=x)
    for H in [1,3,7,16,31,64]:
        A=B=Q(0)
        for i in range(X,2*X):
            x=Q(2*i+1,2)
            left=G(x)/x
            right=G(x+H)/(x+H)
            d=Q(G(x+H)-G(x),H)
            assert d==(x+H)/H*(right-left)+left
            A+=d*d
        for m,u in a.items():
            for n,v in a.items():
                length=max(0,min(2*X,m,n)-max(X,m-H,n-H))
                B+=Q(u*v*length,H*H)
        assert A==B
        yield 'window vs overlap',H,A,B

if __name__=='__main__':
    with Path(__file__).with_name('tail102.csv').open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['test','depth_or_H','value','budget_or_overlap'])
        w.writerows(check())
