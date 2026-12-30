"""Run next to overlap_check.py. Exact counts for selected independent cutoffs."""
import numpy as np
from overlap_check import sieve, check, isqrt
from collections import Counter
from itertools import combinations

ns=[41,145,193,1065,12397,16069,50000,250000,1000000,2000000]
m=sieve(isqrt(3*max(ns)**2))
U=m.cumsum()
print("n,D,I,C,V,S,E,X,pairs,P,R,local_excess,max_bin_excess,L,periods6,zero_signed_shifts,min_defect,first_min_shift,bin5_min_145,Q,Z,required_Z")
for n in ns:
    h=isqrt(3*n*n)
    d=np.flatnonzero(m[n+1:h+1])+n+1
    f=U[h]-U[n]+U[np.minimum(h,2*n*n//d)]-U[np.maximum(n,3*n*n//(2*d))]
    bins=16*(d-n)//n
    I=C=V=S=P=R=pairs=debt=worst=0
    lag=Counter()
    addr=sum((d%p==0).astype(np.int64)<<j for j,p in enumerate([5,7,11,13]))
    defects=np.zeros(15,dtype=np.int64)
    local145=''
    Q=0
    if n==193:
        assert [(x,m[x],f[d==x].item()) for x in (317,323)]==[(317,-1,-4),(323,1,-4)]
    for b in np.unique(bins):
        r=d[bins==b]; y=f[bins==b]; w=m[r]
        if n==145 and b==5:
            assert list(r)==[191,193,197,199] and list(y)==[-10,-10,-12,-12]
        lo=min(y.min(),0);size=max(y.max(),0)-lo+1
        def counts(mask):
            return np.bincount(y[mask]-lo,minlength=size)
        def cuts(mask):
            z=counts(mask&(w==1))-counts(mask&(w==-1))
            z[-lo]-=z.sum()
            return z.cumsum()[:-1]
        a=cuts(r%6==1);c=cuts(r%6==5)
        bits=addr[bins==b]
        states=np.stack([cuts(bits==g) for g in range(16)])
        assert np.array_equal(states.sum(axis=0),a+c)
        costs=np.array([((states[np.arange(16)^shift]-states)**2).sum() for shift in range(1,16)])
        defects+=costs
        Q+=int((states**2).sum())
        if n==145 and b==5:local145=int(costs.min())
        I+=int(a@a+c@c); C+=int(2*(a@c))
        V+=int(a@a+c@c-a@c); S+=int((a-c)@(a-c))
        diff=int((a+c)@(a+c)-3*abs(y).sum())
        debt+=max(0,diff);worst=max(worst,diff)
        if n<=193:
            for i,j in combinations(range(len(r)),2):
                lag[r[j]-r[i]]+=int(w[i]*w[j]*(abs(y[i])+abs(y[j])-abs(y[i]-y[j])))
        p=counts(w==1);q=counts(w==-1)
        levels=abs(np.arange(size)+lo)
        matched=np.minimum(p,q)
        pairs+=int(matched.sum());P+=int(levels@matched);R+=int(levels@abs(p-q))
        assert np.array_equal(cuts(w!=0),a+c)
    E=I+C; X=E-(R+2*P);D=int(abs(f).sum())
    assert E==4*V-3*S and D==R+2*P
    assert (X<=2*D)==(E-3*R<=6*P)==(4*V<=3*(D+S))
    if n<=193:assert sum(lag.values())==X
    if n==41:assert +lag=={2:14} and not -lag
    ref=check(n,U,m)
    assert [D,X,E]==ref[6:9]
    addr=sum((d%p==0).astype(np.int64)<<j for j,p in enumerate([2,3,5,7,11,13]))
    counts6=np.bincount(addr,minlength=64)
    periods=sum(int(np.array_equal(counts6,counts6[np.arange(64)^g])) for g in range(64))
    Z=int(defects.sum())
    assert Z==32*Q-2*E
    print(n,D,I,C,V,S,E,X,pairs,P,R,debt,worst,ref[4],periods,int((defects==0).sum()),defects.min(),1+defects.argmin(),local145,Q,Z,32*Q-6*D,sep=',')
