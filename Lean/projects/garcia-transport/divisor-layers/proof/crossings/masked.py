"""Mask successors, reconstruct using a local change law, compare with component ablations."""
import numpy as np,json
from math import isqrt
N=2**24+8192
lp=np.zeros(N+1,np.int32); sp=np.zeros_like(lp)
w=np.ones(N+1)
for q in range(2,N+1):
    if lp[q]: continue
    lp[q::q]=q
    if q<=19: sp[q::q]=1
    w[q::q]*=-q/(q+1)
    w[q*q::q*q]=0
w[::2]=w[::3]=0
S=w.cumsum();T=(w/np.maximum(1,np.arange(N+1))).cumsum()
def old(n):return S[n-1]-S[n//2]
def C(n):return 2*old(n)/n-(T[n-1]-T[n//2])
def score(X):
    hits=np.zeros(4,int);false=hits.copy();cross=[]; err=0.; minabs=1.
    terms=np.zeros((2,5));last=0.
    for l in range(X//2,X,262144):
        n=np.arange(l,min(X,l+262144)); x=C(n)
        ent=w[n]*(n-1)/(n*(n+1)); leak=-2*old(n)/(n*(n+1))
        pred=[x+ent+leak,x+ent,x+leak,x+np.roll(ent,1)+leak]
        y=C(n+1)
        flip=x*y<0
        cross.extend(n[flip]);err=max(err,np.max(abs(pred[0]-y)));minabs=min(minabs,np.min(abs(x)))
        for i,f in enumerate(pred):
            hits[i]+=np.sum((x*f<0)&flip);false[i]+=np.sum((x*f<0)&~flip)
        mask=lambda a:(sp[a]==0)&(lp[a].astype(np.int64)**2<=a)&(w[a]!=0)
        k=mask(n); m=mask(n+1)
        for i,(u,v) in enumerate([(1.,1.),(k*1.,m*1.)]):
            terms[i]+=np.array([np.sum(u*w[n]*x),np.sum(u*4*S[n]*x/(n+1)-u*4*S[n//2]*x/(n+1)),
                np.sum(u*(y*y+n*(y-x)**2)),np.sum((u-v)*(n+1)*y*y),
                u[0]*(-n[0]*x[0]**2)+v[-1]*(n[-1]+1)*y[-1]**2 if i else -n[0]*x[0]**2+(n[-1]+1)*y[-1]**2])
    assert np.max(abs(terms@np.array([2,-1,1,-1,-1])))<1e-6
    # Same selected heights and frozen anchors as the earlier Mass study.
    n=np.arange(X//2+1,X+1);n=n[mask(n)]
    t=np.sqrt(n).astype(int); b=t*t+t*(n>=t*t+t)
    z=w[n]*C(b)
    # nearest opposite core via adjacent strict sign boundaries in a padded range
    span=np.arange(int(min(b)-2*isqrt(X)),int(max(b)+2*isqrt(X)+1))
    vals=C(span);assert np.all(vals!=0)
    edge=span[:-1][vals[:-1]*vals[1:]<0]
    i=np.searchsorted(edge,b)
    e=np.r_[0,edge,2*X]
    d=np.minimum(b-e[i],e[i+1]+1-b)
    near=d*d<=n; assert np.all(b[near]*2>=n[near])
    return dict(X=X,crossings=len(cross),hits=hits.tolist(),false=false.tolist(),max_err=err,min_abs=minabs,
        all_terms=terms[0].tolist(),selected_terms=terms[1].tolist(),selected=len(n),near=int(near.sum()),
        signed=float(z.sum()),near_signed=float(z[near].sum()),absolute=float(abs(z).sum()),near_absolute=float(abs(z[near]).sum()))
print(json.dumps([score(2**i) for i in range(16,25)],indent=2))
