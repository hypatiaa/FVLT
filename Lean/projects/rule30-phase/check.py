from math import isqrt,gcd
from itertools import accumulate,combinations
from fractions import Fraction
from pathlib import Path
import json
from functools import lru_cache

@lru_cache(None)
def sign(k):
    if gcd(k,6)>1: return 0
    s=1
    p=5
    while p*p<=k:
        if k%p==0:
            k//=p
            if k%p==0: return 0
            s=-s
        p+=2
    return s if k==1 else -s


from cmath import exp,pi
# Initial bit rows extracted from the low bits of ring25 and ring90.
def orbit(seed):
    a=list(map(int,seed))
    out=[]
    for t in range(10):
        out.append((a[-1],a[0],a[1]))
        a=[a[i-1]^(v|a[(i+1)%len(a)]) for i,v in enumerate(a)]
        if t+1==(5 if len(a)==25 else 10):assert a==list(map(int,seed))
    return out
A,B=map(orbit,["1011000001001010001111101","111001010000100110011010100111110110000101100100010111101100010111000001001110100010001101"])
W=[];E=[]
for t,((w,c,e),(v,d,f)) in enumerate(zip(A,B)):
    assert c==d==int('10100'[t%5])
    W.append(w-v)
    E.append((1-c)*(e-f))
    assert W[-1]==(-1)**A[(t+1)%10][1]*E[-1]
assert W==[int(i==4) for i in range(10)] and E==[-v for v in W]
for k in range(10):
    east=sum(v*exp(-2j*pi*k*t/10) for t,v in enumerate(E))
    assert abs(east+exp(-2j*pi*k*4/10))<1e-12

def run(x,interval,G):
    l=isqrt(x)
    h=isqrt(3*x)
    assert interval==[l+1,h]
    a={i:sign(i) for i in range(l+1,h+1) if sign(i)}
    def pref(u):
        return list(accumulate(u.get(i,0) for i in range(h+1)))
    def parts(u):
        m=pref(u)
        base=(m[h]**2-len(u))//2
        band=sum(v*(m[max(i,min(h,2*x//i))]-m[max(i,min(h,3*x//(2*i)))]) for i,v in u.items())
        if len(u)<140:
            assert band==sum(u[i]*u[j] for i,j in combinations(u,2) if 6*x//(i*j)==3)
        return base,band
    def peel(u):
        keep={};rem={};prev=0
        for i,v in u.items():
            if prev and v==-u[prev]:
                rem[prev]=keep.pop(prev)
                rem[i]=v
                prev=0
            else: keep[i]=v;prev=i
        return keep,rem
    base,band=parts(a)
    assert sum(map(Fraction,G))==base+band
    u=a
    prior=[0]*(h+1)
    pop=raw=joint=credit=terminal_credit=net=internal=0
    depths=0
    rp=jp=0
    while True:
        b,r=peel(u)
        row=r or u
        R=sum(v*prior[min(h,2*x//i)] for i,v in row.items())
        L=sum(v*prior[min(h,3*x//(2*i))] for i,v in row.items())
        T=0 if r else sum(parts(u))
        saving=2*min(abs(R),abs(L)) if R*L>=0 else 0
        assert abs(R-L)==abs(R)+abs(L)-saving
        credit+=saving
        terminal_credit+=abs(R-L)+abs(T)-abs(R-L+T)
        pop+=len(row)
        net+=R-L+T
        raw+=abs(R)+abs(L)+abs(T)
        joint+=abs(R-L+T)
        if x==23104:
            assert joint<=pop
            if not r:assert (pop,R,L,T,raw,joint)==(34,5,5,23,35,25)
        rp+=(abs(R)+abs(L)+abs(T)+2)//3
        jp+=(abs(R-L+T)+2)//3
        if jp>pop:raise ValueError(x)
        if rp>pop:fail=True
        elif not depths:fail=False
        if not r:break
        internal+=sum(parts(r))
        depths+=1
        assert sum(r.values())==0
        prior=[z+w for z,w in zip(prior,pref(r))]
        u=b
    assert joint==raw-credit-terminal_credit and net+internal==base+band
    print(x,pop,depths,raw,credit,terminal_credit,joint,net,int(fail),sep=',')
print('x,endpoints,depths,separate_abs,boundary_saving,terminal_saving,joint_abs,signed,raw_C3_failed')
root=Path(__file__).resolve().parent
for item in sorted(json.loads((root/'observations.json').read_text())):run(*item)
run(1296,[37,62],[20])
run(27149,[165,285],[50])
run(23104,[153,263],[6])
