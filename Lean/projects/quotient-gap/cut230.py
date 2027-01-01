"""Python with NumPy. Integer products. No floating point rank selection."""
from math import gcd,isqrt
print('X,mode,k,L,T,cells,pairs,near,absNear,far,absFar,opposite,lost,gained,rankD,rankFloorProxy,nonzeroProxy')
import numpy as np
def test(h):
    X=h**3; top=isqrt(3*X*X); N=top-X
    M=[1]*(top+1)
    prime=bytearray([1])*(top+1)
    for p in range(2,top+1):
        if prime[p]:
            for j in range(p,top+1,p):prime[j]=0; M[j]*=-1
            for j in range(p*p,top+1,p*p):M[j]=0
    for p in (2,3):
        for j in range(p,top+1,p):M[j]=0
    H=1<<((h*h).bit_length()-1); K=(N+h*h-1)//(h*h)
    end=X+((N+H-1)//H)*H
    M.extend([0]*(end-top))
    f=M.copy()
    I=np.flatnonzero(M[X+1:])+X+1
    for i,v in zip(I,np.random.default_rng(X).permutation([M[i] for i in I])):f[i]=int(v)
    signals=[M,f]
    prefixes=[np.cumsum(g,dtype=np.int64).tolist() for g in signals]
    for k in range(H.bit_length()-1):
        L=H>>(k+1); T=2<< (k//2)
        cells=range(X+L,end,2*L)
        rows=[[],[]]
        for b in cells:
            near=[0,0]; count=0
            for m in range(1,L,2):
                if not M[m]:continue
                for t in range(2,min(T,(2*L-1)//m)+1,2):
                    lo=max((b-L)//m+1,b//m+1-t)
                    hi=min(b//m,(b+L)//m-t)
                    for r in range(lo,hi+1):
                        x=m*r; y=x+m*t
                        if M[x] and M[y] and gcd(r,t)==1:
                            assert b-L<x<=b<y<=b+L and M[x]*M[y]==M[r]*M[r+t]
                            count+=1
                            near[0]+=M[x]*M[y];near[1]+=f[x]*f[y]
            assert count<=L*T
            for j,(s,g) in enumerate(zip(prefixes,signals)):
                a=s[b]-s[b-L]; c=s[b+L]-s[b];z=abs(a+c)
                far=a*c-near[j]
                if X<=4096:
                    vals=[g[x]*g[y] for x in range(b-L+1,b+1) if g[x] for y in range(b+1,b+L+1) if g[y] and (y-x)//gcd(x,y)<=T]
                    assert sum(vals)==near[j] and len(vals)==count
                d=(abs(a)+abs(c)-z)//2
                w=max(0,-far); e=(isqrt(z*z+4*w)-z)//2
                assert d*(d+z)==max(0,-a*c) and e*(e+z)<=w<(e+1)*(e+1+z)
                assert abs(e-d)<=isqrt(abs(near[j]))+1
                rows[j].append((count,near[j],abs(near[j]),far,abs(far),int(d>0),int(d>0 and w==0),int(d==0 and w>0),d,e,int(w>0)))
        for mode,row in zip(['actual','shuffle'],rows):
            print(X,mode,k,L,T,len(row),*[sum(sorted(u,reverse=True)[:K]) if j in [8,9] else sum(u) for j,u in enumerate(zip(*row))],sep=',')
for h in [16,32,64,100]:test(h)
