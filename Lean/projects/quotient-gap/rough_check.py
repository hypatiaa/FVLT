"""Run next to overlap_check.py. Cut statistics never assign endpoint credits."""
from overlap_check import isqrt, np, sieve, check
ns=[40,41,145,193,1065,12397,16069,50000,250000,1000000,2000000]
m=sieve(isqrt(3*max(ns)**2)); U=m.cumsum()
print('n,D,Eparity,C,E,paired_units,small_surplus,large_deficit,positive_bins,negative_bins,actual_slack,L')
for n in ns:
    h=isqrt(3*n*n)
    d=np.flatnonzero(m[n+1:h+1])+n+1
    v=m[d]; k=np.gcd(d,5005); r=d//k
    assert np.all(m[r]*m[k]==v)
    f=U[h]-U[n]+U[np.minimum(h,2*n*n//d)]-U[np.maximum(n,3*n*n//(2*d))]
    bins=16*(d-n)//n
    D=int(abs(f).sum())
    E=P=C=pair=small=large=pos=neg=0
    for b in np.unique(bins):
        mask=bins==b
        y=f[mask]; w=v[mask]; u=m[k[mask]]
        assert len(np.unique(r[mask]))==len(y)
        lo=min(0,y.min()); size=max(0,y.max())-lo+1
        def pulse(select):
            q=np.bincount(y[select]-lo,minlength=size)
            q[-lo]-=q.sum()
            return q.cumsum()[:-1]
        def signed(sign):
            return pulse((w==1)&(u==sign))-pulse((w==-1)&(u==sign))
        a=signed(1); c=signed(-1)
        E+=int((a+c)@(a+c));P+=int((a-c)@(a-c))
        cross=int(a@c); C+=cross;pos+=int(cross>0);neg+=int(cross<0)
        H=abs(a+c)
        counts=abs(pulse(w==1))+abs(pulse(w==-1))
        assert np.all(counts>=H) and not ((counts-H)%2).any()
        pair+=int(((counts-H)//2).sum())
        extra=H*(3-H)
        small+=int(extra[extra>0].sum());large-=int(extra[extra<0].sum())
    ref=check(n,U,m)
    assert [D,E]==[ref[6],ref[8]] and E==P+4*C
    assert 3*D-E==6*pair+small-large and D-2*pair==ref[4]
    print(n,D,P,C,E,pair,small,large,pos,neg,3*D-E,ref[4],sep=',')
