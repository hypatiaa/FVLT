"""Directed integer bounds on T = (pi^2 / 6) C, including exact Möbius inversion."""
import csv
from math import gcd
M=10**6
B=10**24
mu=[1]*(M+1)
num=[1]*(M+1);den=[1]*(M+1)
for p in range(2,M+1):
    if den[p]!=1:continue
    for i in range(p,M+1,p):
        num[i]*=p;den[i]*=p+1;mu[i]*=-1
    for i in range(p*p,M+1,p*p):mu[i]=0
def bounds(n,d):
    return (n//d,-((-n)//d))
x=[0]*(M+1);y=x.copy();u=x.copy();v=x.copy()
for i in range(1,M+1):
    if i%2==0 or i%3==0:mu[i]=0
    if mu[i]:
        t=mu[i]*num[i]*B
        x[i],y[i]=bounds(t,den[i])
        u[i],v[i]=bounds(t,2*i*den[i])
del num,den
lo=[0]*(M+1);hi=lo.copy()
for d in range(1,M//2+1):
    if not mu[d]:continue
    a=b=c=e=0
    for r in range(d,M+1,d):
        if mu[r]:
            L=a//r-e;H=-((-b)//r)-c
            if mu[d]<0:L,H=-H,-L
            lo[r]+=L;hi[r]+=H
        a+=x[r];b+=y[r];c+=u[r];e+=v[r]
        if (r//d)%2:
            j=(r+d)//2
            a-=x[j];b-=y[j];c-=u[j];e-=v[j]
l=h=0;start=35;s=0
with open('certified_ranges.csv','w',newline='') as f:
    out=csv.writer(f);out.writerow('first last sign min_lower max_upper denominator'.split())
    for r in range(1,M+1):
        t=[lo[r]*x[r],lo[r]*y[r],hi[r]*x[r],hi[r]*y[r]]
        l+=min(t);h+=max(t)
        if r<35:continue
        assert l>0 or h<0,r
        if r==35 or s!=(l>0):
            if r!=35:out.writerow([start,r-1,1 if s else -1,mn,mx,B*B])
            start=r;s=l>0;mn=l;mx=h
        mn=min(mn,l);mx=max(mx,h)
        if r in (9131,92149,297913,M):print(r,l,h,B*B)
    out.writerow([start,M,1 if s else -1,mn,mx,B*B])
