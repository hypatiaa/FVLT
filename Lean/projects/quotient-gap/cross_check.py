"""Run python -B cross_check.py > cross.csv beside grid_check.py."""
from pathlib import Path
from math import gcd,isqrt
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'grid_check.py').exists() else here.parent/'SmallGrid'))
from grid_check import sieve
from bisect import bisect_right
from itertools import accumulate
from decimal import Decimal, localcontext
from cmath import exp,pi

def tick(n,a,b):
    # Decimal.ln rounds correctly. Enclose both the input and output.
    with localcontext() as c:
        c.prec=36
        x=Decimal(a)/b
        lo=(x.next_minus().ln().next_minus()*n).next_minus()
        hi=(x.next_plus().ln().next_plus()*n).next_plus()
        assert int(lo)==int(hi)
        return int(lo)

def phase(n,mu,H,Q):
    V=[a for a in range(n+1,H+1) if mu[a]]
    T=[tick(n,a,n) for a in V]
    p=list(accumulate((mu[a] for a in V),initial=0))
    lo,hi=tick(n,3,2),tick(n,2,1)
    N=4*n
    F=W=p[-1]**2
    A=B=0
    for a,t in zip(V,T):
        i=bisect_right(V,3*n*n//(2*a))
        j=bisect_right(V,2*n*n//a)
        r=bisect_right(T,lo-t)
        s=bisect_right(T,hi-t)
        assert 0<=r-i<=4 and 0<=s-j<=4
        F+=mu[a]*(p[s]-p[r])
        W+=mu[a]*(p[j]-p[i])
        A+=1+(3*n*n<2*a*a<=4*n*n)
        b=((a+n)//Q+1)*Q-a
        if b<=H and a!=b: B+=mu[a]*mu[b]*(1+(3*n*n<2*a*b<=4*n*n))
    L=W-A-B
    assert abs(F-W)<=8*len(V) and abs(F-L)<=12*len(V)
    if n==900:
        Z=0j
        for k in range(N):
            d=sum(mu[a]*exp(2j*pi*k*t/N) for a,t in zip(V,T))
            c=(k==0)+sum(exp(-2j*pi*k*m/N) for m in range(lo+1,hi+1))/N
            Z+=c*d*d
        assert abs(Z-F)<1e-6 and L==4
    return F,W,A,B,L

def check(n,mu):
    H=isqrt(3*n*n)
    Q=max(4,1<<(H-n).bit_length())
    sites=[x for x in range(n//82+1,n//81+1) if mu[x] and gcd(x,5*7*13*17*19*23*97*127)==1]
    labels=(85,91,95,97,115,119,127,133)
    assert len({p*x for x in sites for p in labels})==8*len(sites)
    assigned=set()
    D=sum(bool(mu[a]) for a in range(n+1,H+1))
    late=sum(1 for a in range(n+1,H+1) if mu[a] and
             (b:=((a+n)//Q+1)*Q-a)<=H and a<b and mu[b])
    seen=set()
    P=M=A=cycles=total=0
    groups=[]
    for residue in (1,3,5,7):
        V=[x for x in sites if x%8==residue]
        m=len(V)
        S=sum(mu[x] for x in V)
        groups.append(S)
        total+=8*S*S
        cycles+=m*(m-1)//2
        for x in V:
            for y in V:
                packet=[]
                for p,q in [(85,119),(95,133),(97,115),(91,127)]:
                    a,b=p*x,q*y
                    assert n<a<b<=H and (a+b)%Q
                    assert 3*n*n<2*a*b<=4*n*n
                    assert mu[a]==(-1 if p==97 else 1)*mu[x]
                    assert mu[b]==(-1 if q==127 else 1)*mu[y]
                    if x==y:
                        assert a not in assigned and b not in assigned
                        assigned.update((a,b))
                    packet.append(4*mu[a]*mu[b])
                    assert (a,b) not in seen
                    seen.add((a,b))
                    P+=2*(mu[a]+mu[b])**2
                    M+=2*(mu[a]-mu[b])**2
                    A+=4
                assert sum(packet)==0 and sum(packet[:2])==8*mu[x]*mu[y]
                if x<y:
                    assert 85*x*119*y==85*y*119*x!=95*x*133*y==95*y*133*x
                    assert 119*y*95*x==133*y*85*x
                    assert 119*x*95*y==133*x*85*y
                    assert 119*y*85*y!=119*x*85*x
    assert len(seen)==8*cycles+4*len(sites)
    assert len(assigned)==8*len(sites)
    assert P==A==M
    extra=phase(n,mu,H,Q) if n<=200000 else ('',)*5
    return n,D,D*(D-1)//2-late,len(sites),cycles,len(seen),len(assigned)//2,*groups,P,A,M,total,-total,*extra

if __name__=='__main__':
    ns=[900,10000,50000,100000,200000,500000,1000000,2000000]
    mu=sieve(isqrt(3*ns[-1]**2))
    print('n,D,early_edges,cofactors,cycles,edges,disjoint_edges,S1,S3,S5,S7,P,A,M,block,counterblock,F,W,diagonal,late_signed,L')
    for n in ns: print(*check(n,mu),sep=',')
