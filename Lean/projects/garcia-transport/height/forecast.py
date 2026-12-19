import numpy as np, csv
from math import pi,gcd
import sys
sys.path.insert(0,'../latent')
from density import rows
M=1000000
ix=np.arange(M+1)
rho=np.ones(M+1)
mu=np.ones(M+1,dtype='b')
for p in range(2,M+1):
    if rho[p]!=1:continue
    rho[p::p]*=p/(p+1)
    mu[p::p]*=-1
    if p*p<=M:mu[p*p::p*p]=0
mu[::2]=mu[::3]=0
w=mu*rho
inc=np.zeros(M+1)
for d in np.flatnonzero(mu[:M//2+1]):
    j=ix[1:M//d+1]
    a=w[d::d]
    u=np.concatenate(([0.],np.cumsum(a)))
    v=np.concatenate(([0.],np.cumsum(a/j)))
    inc[d::d]+=mu[d]/d*((u[:-1]-u[j//2])/j-0.5*(v[:-1]-v[j//2]))
C=np.cumsum(inc*w)*(6/pi**2)
test=np.zeros(501)
for a,b,s,f in rows(500):test[b]+=2*s*f
assert np.max(abs(C[:501]-np.cumsum(test)))<1e-10
with open('density_ranges.csv','w',newline='') as f:
    out=csv.writer(f);out.writerow('start end argmin min max end_value'.split())
    for a,b in ((35,250),(251,1000),(1001,10000),(10001,100000),(100001,M)):
        x=C[a:b+1];r=[a,b,a+int(x.argmin()),min(x),max(x),x[-1]]
        print(r);out.writerow(r)
with open('frozen.csv','w',newline='') as f:
    out=csv.writer(f);out.writerow('N Y coefficient predicted_net predicted_free predicted_internal'.split())
    for y in (251,260,275,300,320,350,375,400,425,450,475,500):
        for n in (y**3,(y+1)**3-1):
            out.writerow([n,y,C[y],-n*C[y],0,0])
