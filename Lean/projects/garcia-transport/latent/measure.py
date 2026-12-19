import numpy as np, csv, hashlib
from pathlib import Path
from math import gcd
assert hashlib.sha256(Path('predictions.csv').read_bytes()).hexdigest()=='bf19924e2727e8fd5afa924d595322cd1c7147bbd352d09414dce2e91c720359'
cases=list(csv.DictReader(open('predictions.csv')))
M=max(int(row['N']) for row in cases)
mu=np.ones(M+1,dtype=np.int8)
prime=np.ones(M+1,dtype=bool)
for p in range(2,int(M**.5)+1):
    if prime[p]:prime[p*p::p]=False
for p in np.flatnonzero(prime[2:])+2:
    mu[p::p]*=-1
    if p*p<=M:mu[p*p::p*p]=0
mu[::2]=mu[::3]=0
def measure(n,y):
    # Ascending first unused endpoint has no available predecessor.
    # It consumes the earliest unused opposite, pairing by rank within sign.
    lo=n//2+1
    band=mu[lo:n+1]
    pos=np.flatnonzero(band==1).astype('i')+lo
    neg=np.flatnonzero(band==-1).astype('i')+lo
    k=min(len(pos),len(neg))
    mate=np.zeros(n+1,dtype='i')
    mate[pos[:k]]=neg[:k];mate[neg[:k]]=pos[:k]
    tail=pos[k:] if len(pos)>k else neg[k:]
    width=int(tail[-1]-tail[0]) if len(tail) else 0
    jump=int(np.max(abs(pos[:k]-neg[:k])))
    same=opp=free=internal=both=net=0
    for b in range(2,y+1):
        if not mu[b]:continue
        for a in range(b//2+1,b):
            if not mu[a] or gcd(a,b)>1:continue
            d=np.arange(n//(2*a)+1,n//b+1,dtype='i')
            u,v=d*a,d*b
            ok=(mu[u]*mu[v])!=0
            u,v=u[ok],v[ok]
            j,l=mate[u],mate[v]
            free+=int(((j==0)&(l==0)).sum())
            internal+=int((j==v).sum())
            go=((j!=0)|(l!=0))&(j!=v)
            flip=(j!=0)&((l==0)|(np.minimum(u,j)<np.minimum(v,l)))
            w=np.where(flip,j,l)[go];z=np.where(flip,v,u)[go]
            high=np.maximum(w,z)>y*np.gcd(w,z)
            both+=int((~high).sum())
            s=mu[w[high]]*mu[z[high]]
            same+=int((s==-1).sum());opp+=int((s==1).sum())
    return same,opp,free,internal,both,width,jump
with open('observed.csv','w',newline='') as f:
    out=csv.writer(f);out.writerow('N Y neg pos actual_net error free internal low_low tailwidth jump'.split())
    for row in cases:
        n,y=int(row['N']),int(row['Y'])
        neg,pos,free,internal,both,width,jump=measure(n,y)
        net=2*(pos-neg)
        err=net-int(row['predicted_net'])
        assert err==2*(free-internal) and both%2==0
        assert neg+pos+free+internal+both==int(row['low_same'])+int(row['low_opposite'])
        out.writerow([n,y,neg,pos,net,err,free,internal,both,width,jump]);f.flush()
