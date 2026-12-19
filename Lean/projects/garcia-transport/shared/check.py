from pathlib import Path
import csv,hashlib,math
import numpy as np
assert hashlib.sha256(Path('frozen.csv').read_bytes()).hexdigest()=='78d9742db29b8521c801fcefa4658617757d5e485f801c6678fca2d0eab36a98'
rows=list(csv.DictReader(open('frozen.csv')))
M=max(int(r['N']) for r in rows)
m=np.ones(M+1,dtype='b');prime=np.ones(M+1,dtype=bool);rad=np.ones(M+1,dtype='i')
for p in range(2,math.isqrt(M)+1):
    if prime[p]:prime[p*p::p]=False
for p in np.flatnonzero(prime[2:])+2:
    m[p::p]*=-1;rad[p::p]*=p
    if p*p<=M:m[p*p::p*p]=0
m[::2]=m[::3]=0
print('N primes composites_signed V disjoint_V overlap squareful_support')
for r in rows:
    n,h,p,s,v,c,u,w,t=[int(x) for x in list(r.values())[:-1]]
    b=slice(n//2+1,n+1)
    a=rad[b]
    rv=m[a]*np.where(a>h,1,-1)
    assert p==prime[b].sum() and v==m[b].sum() and s==m[b][~prime[b]].sum()
    assert u==rv.sum() and w==v-u
    print(n,p,s,v,u,w,np.count_nonzero(rv-m[b]))
for key in ['V','disjoint_V','half_root_V','smooth_V']:
    d=[abs(float(r[key])-int(r['V'])) for r in rows]
    print(key,'hits',d.count(0),'MAE',sum(d)/len(d))
