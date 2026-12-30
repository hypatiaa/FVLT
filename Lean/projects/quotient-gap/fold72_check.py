"""Bilinear exact signed folds on the fixed clock. Sieve and balanced assignment as in GainBand."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,gcd
from bisect import bisect_left,bisect_right
from itertools import accumulate
import sys
import numpy as np
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here if (here/'grid_check.py').exists() else here.parent/'SmallGrid'))
from grid_check import sieve

def refresh(n,V,f):
    w=f.copy()
    while True:
        active=[i for i,x in enumerate(w) if x]
        if len(active)<2: return w
        gap={i:min(V[i]-V[active[j-1]] if j else n,
                   V[active[j+1]]-V[i] if j+1<len(active) else n)
             for j,i in enumerate(active)}
        changed=False
        h=1
        while h<max(gap.values()):
            for i,d in gap.items():
                if not w[i] or not h<d<=2*h: continue
                a=V[i]
                choices=(j for j in range(bisect_left(V,a-2*h),bisect_right(V,a+2*h)) if w[j]==-w[i])
                j=min(choices,key=lambda k:(abs(V[k]-a),k),default=None)
                if j is not None:
                    assert w[i]*w[j]==-1
                    w[i]=w[j]=0
                    changed=True
            h*=2
        if not changed: return w

def assign(n,V,W,H):
    Q=F(16,9)
    order=[]
    for idx,a in enumerate(V):
        z=F(a**4,3*n**4)
        i=next(i for i in (-2,-1,0,1) if z<Q**(i+1))
        r=z/Q**i
        assert 1<r<Q and r*r!=Q
        order.append((min(r,Q/r),idx,i,1 if r*r<Q else -1))
    order.sort()
    assert len(set(o[0] for o in order))==len(V)
    D=len(V)
    d=3*H
    q=1<<(8*H*((D+H-1)//H)-1).bit_length()
    J=[0]*D
    Y=np.zeros((2,d),dtype=np.int64)
    W=np.array(W,dtype=np.int64)
    t=np.arange(d)[:,None]
    for start in range(0,D,H):
        part=order[start:start+H]
        idx=np.array([o[1] for o in part])
        sign=np.array([o[3] for o in part])
        ticks=np.array([o[2]+int(o[3]<0) for o in part])*q
        base=4*start+1+np.arange(len(part))
        proposed=ticks+(base+t)*sign
        weights=W[:,idx]
        dots=sum(Y[i,proposed%d]@weights[i] for i in range(2))
        j=int(dots.argmin())
        assert d*int(dots[j])<=int(Y.sum(axis=1)@weights.sum(axis=1))
        for i in range(2):
            np.add.at(Y[i],proposed[j]%d,weights[i])
        for v,k in zip(idx,proposed[j]): J[v]=int(k)
    assert J==sorted(set(J)) and 2*3*q>=W.size
    assert d*int((Y*Y).sum())-int((Y.sum(axis=1)**2).sum())<=2*d*int((W*W).sum())
    return q,J


def fold(t,d,N):
    r=N//d
    k=min(t%d,(-t)%d)
    if r==1: return F(2*(6*k<d)+(6*k==d),2)
    b=2*(3*k<d)+(3*k==d)
    assert r%6 in (2,4)
    return F(2*(r//3)+b if r%6==2 else 2*(r//3+1)-b,2*r)



def example(n,mode):
    mu=sieve(isqrt(3*n*n))
    A=[a for a in range(n+1,len(mu)) if mu[a]]
    f=[mu[a] for a in A]
    g=refresh(n,A,f)
    q,J=assign(n,A,[f,g],1<<((n.bit_length()-1)//2))
    V=[(a,j,z) for a,j,z in zip(A,J,f if mode=='full' else g) if z]
    N=6*q
    K=[]
    d=3
    while d<=N:
        r=N//d
        w=[int(2*r*fold(t,d,N))-2*(r//3)-1 for t in range(d)]
        assert set(w)<=set([-1,0,1])
        K.append([[s*z*w[(i+j)%d] for _,j,z in V] for _,i,s in V])
        d*=2
    return V,K,N

def columns(V,K,u):
    return [[int(s==1),int(s==-1)]+[sum(x*y for x,y in zip(B[i],u)) for B in K]
            for i,(_,_,s) in enumerate(V)]

def apply(C,u):
    return [sum(x*y for x,y in zip(col,u)) for col in zip(*C)]

# Sage 10.9 on Nucleus generated these candidate multiplicities. Only
# the integer certificates below enter verification, independent of search.
solutions={"full":[[0,0,0,0,0,0,0,0,0,0,0,0,8,9,0,0,0,0,0,0,0,0,0,0,8,11,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,7,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,6,0,13,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,7,0,4,0,0,0,0,0,0,0,0,0,5,0,6,2,0,0,0,0,0,0,0,0,0,0,0,0,8,0,0,0,11,0,0,3,0,0,0,0,0,0,0,5,0,0,0,0,2,0,0,8,0,0,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,2,0,5,0,0,4,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,9,10,0,0,0,0,7,0,1,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,12,0,0,0,0,0,0,0,0,3,0,0,0,0,0,10,0,0,0,0,0,15,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,7,0,0,0,0,0,0,0,9,0,0,0,0,0,7,0,2,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,4,0,0,0,6,0,0,9,0,2,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,2,0,0,0,4,0,0,0,0,0,0,3,0,0,0,0,2,0,8,2,0,0]],"refresh":[[0,0,0,3,1,0,2,0,0,0,0,1,0,0,4,4,0,0,0,0,0,0,0,0,0,0,0,0,6,1,4,3,0,0,0,2,0,0,0,0,0,3,0,0,0,0,3,0,2,0,0,1,8,0,5,0,0,0,0,0,0,1,2,0,0,0,6,0,0,0,2,0,5,0,4,0,0,1,1,2,1,6,0,0,4,0,0,1,0,1,1],[0,0,1,1,0,0,0,0,0,0,0,0,0,2,2,1,0,0,0,3,0,0,0,1,5,2,1,2,1,0,2,0,7,0,0,0,0,0,3,0,0,1,3,3,4,0,0,0,0,0,0,0,0,1,4,4,3,4,0,2,3,3,2,0,0,1,0,0,0,0,2,1,0,0,0,0,0,2,1,1,2,1,1,0,1,1,1,0,2,3,0]]}

def search(C):
    """Optional Sage candidate search on integer rows. Output can vary."""
    from sage.all import ZZ,matrix,identity_matrix
    C=matrix(ZZ,C)
    D=C.nrows()
    h=[1]*D
    for _ in range(20):
        I=[i for i in range(D) if h[i]]
        X=identity_matrix(ZZ,len(I)).augment(1000*C.matrix_from_rows(I))
        M=X.LLL()
        m=sum(t>0 for t in h)
        for v in M.rows():
            if any(v[len(I):]): continue
            for sign in [1,-1]:
                a=[h[i]+sign*v[j] for j,i in enumerate(I)]
                if min(a)>=0 and sum(t>0 for t in a)<sum(h[i]>0 for i in I):
                    for j,i in enumerate(I): h[i]=a[j]
        if sum(t>0 for t in h)==m: break
    return list(map(int,h))

def audit(mode,y,z):
    V,K,N=example(900,mode)
    D=len(V); u=[1]*D
    assert len(y)==len(z)==D and all(type(t)==int and t>=0 for t in y+z)
    for f,v in [(u,y),(y,z)]:
        C=columns(V,K,f)
        assert apply(C,u)==apply(C,v)
    # Assign each label once to a joint address, preserving the sign.
    joint=set()
    for sign in [-1,1]:
        I=[i for i,(_,_,s) in enumerate(V) if s==sign]
        def expand(w): return [i for i in I for _ in range(w[i])]
        a,b=expand(y),expand(z)
        assert len(a)==len(b)==len(I)
        joint.update(zip(a,b))
    assert len(joint)<=sum(map(bool,y))+sum(map(bool,z))
    M=sum(s for _,_,s in V)
    def direct(v,w):
        return sum(v[i]*w[j]*s*t*(1+int(2430000<2*a*b<=3240000))
          for i,(a,_,s) in enumerate(V) for j,(b,_,t) in enumerate(V))
    def periods(v,w):
        out=[]
        prev=F(M*M,3)
        d=3
        for B in K:
            r=N//d
            P=F(sum(v[i]*w[j]*t for i,row in enumerate(B) for j,t in enumerate(row))+
                (2*(r//3)+1)*M*M,2*r)
            out.append(P-prev)
            prev=P
            d*=2
        assert F(4*M*M,3)+sum(out)==direct(v,w)
        return out
    c=periods(u,u)
    assert c==periods(y,u)==periods(y,z)==periods(z,y)
    assert direct(y,z)==direct(u,u)==254
    # Independent floating Fourier check. Sum of ticks, no complex conjugation on the inputs.
    def fft(v):
        x=np.zeros(N)
        for (_,j,s),w in zip(V,v): x[j%N]=s*w
        return np.fft.fft(x)
    H=np.array([float(fold(t,N,N)) for t in range(N)])
    waves=fft(y)*fft(z)*np.fft.fft(H).conj()/N
    order=N//np.gcd(np.arange(N),N)
    for l,v in enumerate(c):
        assert abs(waves[order==3*2**l].sum()-float(v))<1e-7
    print(mode,N,D,sum(map(bool,y)),sum(map(bool,z)),len(joint),M,direct(y,z),
        direct(y,y),direct(z,z),sum(a*b for a,b in zip(y,z)),
        ':'.join(map(str,c)),sep=',')

if __name__=='__main__':
    print('mode,N,D,left,right,joint,M,bilinear,left_square,right_square,same_address_diagonal,conductors_from_3')
    for name,(y,z) in solutions.items(): audit(name,y,z)
