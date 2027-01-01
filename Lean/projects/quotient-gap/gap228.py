"""Python 3 and NumPy. Integral sums, with denominators given in the header."""
from math import isqrt
import numpy as np
def near(a,D):
    # sum ordered products, diagonal included
    s=np.r_[0,np.cumsum(a,dtype=np.int64)]
    t=np.arange(len(a))
    assert len(a)*int(np.max(abs(a)))**2*(2*D+1)<2**63
    return int(a@(s[np.minimum(t+D+1,len(a))]-s[np.maximum(t-D,0)]))
def tri(a,D):
    p=np.r_[0,np.cumsum(a,dtype=np.int64),np.full(D,int(a.sum()),dtype=np.int64)]
    s=p[1:]-p[np.maximum(0,np.arange(1,len(p))-D-1)]
    assert int(np.max(abs(s)))**2*len(s)<2**63
    return int(s@s)
def test(h):
    X=h**3; top=isqrt(3*X*X); J=isqrt(isqrt(X))
    assert 2*J<=h
    pr=np.ones(top+1,dtype=bool)
    for q in range(2,isqrt(top)+1):
        if pr[q]:pr[q*q::q]=False
    om=np.zeros(top+1,dtype=np.int8)
    sq=np.ones(top+1,dtype=bool)
    for q in np.flatnonzero(pr[2:])+2:
        om[q::q]+=1
        if q*q<=top:sq[q*q::q*q]=False
    sq[::2]=False;sq[::3]=False
    om=om[X+1:]*sq[X+1:]
    f=np.where(om,1-2*(om%2),0)
    I=np.flatnonzero(f)
    for mode in ['actual','permuted','cluster']:
        g=f.copy()
        if mode=='permuted':g[I]=np.random.default_rng(X).permutation(f[I])
        if mode=='cluster':g[I]=np.sort(f[I])
        S=np.r_[0,np.cumsum(g,dtype=np.int64)]
        t=np.flatnonzero(S%h==0)
        gaps=[(int(a),int(b)) for a,b in zip(t,t[1:]) if S[a]!=S[b]]
        p=rem=0
        for i in I:
            rem+=int(g[i])
            if abs(rem)==h:p+=1;rem=0
        assert p==len(gaps)
        def boxes(v):
            s=np.r_[0,np.cumsum(v,dtype=np.int64)]
            return s[J:]-s[:-J]
        A=boxes(g)
        B=boxes(g*(om==1))
        C=boxes(g*(om==2))
        E=int(A@A)
        for D in [1,J,h,h*h-1]:
            sel=mass=close=envelope=pure=semi=higher=mixed=0
            selTri=selDiag=0
            for a,b in gaps:
                sl=slice(a,b-J)
                x=A[sl];y=B[sl];z=C[sl];w=x-y-z
                assert len(x)==b-a-J
                u=int(x.sum())
                assert abs(u-J*int(S[b]-S[a]))<=J*J
                assert J*J*h*h<=4*len(x)*int(x@x)
                sel+=int(x@x);mass+=u*u
                v=near(x,D)
                if h==10:assert v==sum(int(x[i])*int(x[j]) for i in range(len(x)) for j in range(max(0,i-D),min(i+D+1,len(x))))
                selTri+=tri(x,D)
                selDiag+=tri(y,D)+tri(z,D)+tri(w,D)
                if h==10: assert tri(x,D)==sum(near(x,k) for k in range(D+1))
                close+=v;envelope+=near(abs(x),D)
                l,r,s=near(y,D),near(z,D),near(w,D)
                pure+=l;semi+=r;higher+=s;mixed+=v-l-r-s
            assert abs(close)<=envelope<=(2*D+1)*sel and sel<=E
            assert (p*h*J)**2<=4*len(g)*sel
            assert p*(h-J)**2*J**2<=mass<=p*(h+J)**2*J**2
            totalTri=tri(A,D)
            totalDiag=tri(B,D)+tri(C,D)+tri(A-B-C,D)
            assert selTri<=(D+1)**2*sel and totalTri<=(D+1)**2*E
            if D+1==h*h:
                assert p*h*h*J*J*(D+1)<=8*selTri+len(g)*J*J*(D+1)
                assert selTri<=(len(g)+p*h*h)*J*J*(D+1)
            assert tri(B,D)*(len(B)+D)>=(D+1)**2*int(B.sum())**2
            print(X,h,J,mode,D,p,J**2,E,sel,mass,close,mass-close,envelope,pure,semi,higher,mixed,J**2*(D+1),selTri,selDiag,selTri-selDiag,totalTri,totalDiag,totalTri-totalDiag,sep=',')
print('X,h,J,mode,D,hits,den,globalSq,selectedSq,allPairs,near,far,absNear,prime,semi,higher,mixed,triDen,selTri,selDiag,selMix,globalTri,globalDiag,globalMix')
for h in [10,20,40,80,100]:test(h)
