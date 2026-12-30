"""Run alongside depth.csv. All phase samples below are doubled integers."""
from pathlib import Path
from csv import DictReader

print("n,mode,W,measurement0,twiceFthird,twiceFtwoThirds,Fone,lag0mod3,lag0mod6")
data=Path(__file__).with_name("depth.csv")
if not data.exists(): data=data.parent.parent/"DepthVernier"/"depth.csv"
with data.open() as f:
    for r in DictReader(f):
        C=list(map(int,r["lag_totals"].split("|")))
        # Twice the cosine at h*pi/3, indexed modulo six.
        w=(2,1,-1,-2,-1,1)
        def probe(j):
            return sum(c*w[(j*h)%6] for h,c in enumerate(C))
        W=int(r["W"])
        assert probe(0)==2*W and probe(3)==2*int(r["alternating"])
        A=sum(C[::3])
        B=sum(C[::6])
        assert W+probe(2)==3*A
        assert sum(probe(j) for j in range(6))==12*B
        assert probe(3)//2+probe(1)==3*(2*B-A)
        print(r["n"],r["mode"],W,4*W,probe(1),probe(2),probe(3)//2,A,B,sep=",")
