"""Run python fold_check.py > fold.csv. All sums use integer endpoints."""
from bisect import bisect_right
from math import isqrt
from itertools import accumulate

def sieve(H):
    mu=[1]*(H+1)
    prime=bytearray([1])*(H+1)
    for p in range(2,H+1):
        if prime[p]:
            for i in range(p,H+1,p):
                prime[i]=0
                mu[i]*=-1
            for i in range(p*p,H+1,p*p):
                mu[i]=0
    for i in range(0,H+1,2): mu[i]=0
    for i in range(0,H+1,3): mu[i]=0


    return mu

from pathlib import Path
import csv

def check(n):
    H=isqrt(3*n*n)
    mu=sieve(H)
    V=[a for a in range(n+1,H+1) if mu[a]]
    D=len(V)
    q=1<<(2*H).bit_length()
    Q=max(4,1<<(H-n).bit_length())
    m=q//4
    k=m.bit_length()-1
    idx={}
    x=1
    for i in range(m):
        idx[x]=idx[q-x]=i
        x=x*5%q
    assert x==1 and len(idx)==2*m
    bins=[0]*k
    ratios=[0]*m
    used=set()
    def weight(a,b):
        return mu[a]*mu[b]*(1+(3*n*n<2*a*b<=4*n*n))
    A=ratios[0]=sum(weight(a,a) for a in V)
    for i,a in enumerate(V):
        for b in V[i+1:]:
            g=weight(a,b)
            r=(idx[b]-idx[a])%m
            ratios[r]+=g
            ratios[-r]+=g
            u=max((b-a)&-(b-a),(a+b)&-(a+b))
            t=u.bit_length()-3
            assert u==4*(r&-r)
            bins[t]+=2*g
            if u>=Q:
                assert (a+b)%Q==0 and a not in used and b not in used
                used.update((a,b))
    cut=Q.bit_length()-3
    L,B=sum(bins[:cut]),sum(bins[cut:])
    W=sum(ratios)
    shells=[]
    for j in range(1,k+1):
        d=1<<j
        shell=d*sum(ratios[::d])-d//2*sum(ratios[::d//2])
        assert shell==d//2*(A+sum(bins[j:])-bins[j-1])
        shells.append(shell)
    R=sum(shells)
    assert W==A+B+L and abs(B)<=2*D and R-m*A==-W
    assert abs(R-m*A+L)<=4*D
    return [n,H,D,q,Q,A,len(used)//2,B,L,W,m*A,R,'|'.join(map(str,shells))]

if __name__=='__main__':
    p=Path(__file__).resolve().with_name('gauss.csv')
    if not p.exists(): p=p.parent.parent/'GaussShift'/p.name
    print('n,H,D,q,Qstar,A,late_edges,B,L,W,mA,R,shells')
    for row in csv.DictReader(p.read_text().splitlines()):
        v=check(int(row['n']))
        for i,key in enumerate('n H D q _ diagonal _ _ _ W total_even other_even chi8'.split()):
            if key!='_': assert int(row[key])==int(str(v[i]).split('|')[0])
        print(*v,sep=',')
