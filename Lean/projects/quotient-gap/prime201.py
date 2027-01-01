"""Exact prime owner accounting. Counterfactual sign changes are finite controls only."""
from math import isqrt,gcd
from array import array
import csv,sys
def root(n):
    l,r=0,n
    while r-l>1:
        m=(l+r)//2
        if m**3<n:l=m
        else:r=m
    return r

sizes=[64,125,216,900,5000,10000,100000,1000000,8000000]
N=isqrt(3*max(sizes)**2)
lp=array('I',[0])*(N+1)
mu=array('b',[0])*(N+1)
mu[1]=1
for i in range(2,N+1):
    if not lp[i]:
        lp[i]=i
        if i*i<=N:
            for j in range(i*i,N+1,i):
                if not lp[j]:lp[j]=i
    k=i//lp[i]
    if k%lp[i]:mu[i]=-mu[k]

writer=csv.writer(sys.stdout,lineterminator='\n')
writer.writerow('n h mode occupied pulses energy tail prime_work small_owner_work other_owner_work first_hit'.split())
for n in sizes:
    h=root(n)
    assert (h-1)**3<n<=h**3
    rows=[]
    for i in range(n+1,isqrt(3*n*n)+1):
        if i%6 not in (1,5):continue
        q=lp[i]
        m=i//q
        parent=mu[m] if m%q else 0
        assert mu[i]==-parent and m<n
        if parent:rows.append((i,q,parent))
    for mode in ['actual','omit5','omit5_7_11','positive']:
        z=k=sm=big=first=0
        for i,q,v in rows:
            if mode=='positive':v=-1
            if mode=='omit5' and i%5==0:v=-v
            if mode=='omit5_7_11':
                for p in (5,7,11):
                    if i%p==0:v=-v
            if q<=h:sm+=v*z
            else:big+=v*z
            z-=v
            if abs(z)==h:
                if not k:first=i
                k+=1
                z=0
        assert k*h*h+z*z==len(rows)-2*(sm+big)
        writer.writerow([n,h,mode,len(rows),k,k*h*h,z,sm+big,sm,big,first])
