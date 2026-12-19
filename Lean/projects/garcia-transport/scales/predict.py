"""Frozen context only. No upper denominator band or its signs."""
from pathlib import Path
import csv
import sys
sys.path.insert(0,'../latent')
import numpy as np
from math import pi
M=12000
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
with open('forecast.csv','w',newline='') as f:
    out=csv.writer(f);out.writerow(['N','Y','C','predicted_H','reversal'])
    for n in (100000,200000,400000,800000):
        for y in range(8000,M+1):
            out.writerow([n,y,C[y],-n*C[y],int(C[y]*C[y-1]<0)])
