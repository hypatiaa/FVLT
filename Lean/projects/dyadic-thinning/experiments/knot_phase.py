"""Exact knotB0 median phase predictor. No target evaluations before reveal."""
import hashlib, json, math, os, random
VERSION="knotB0/1"
def F(t):return (t+5)//6+(t+1)//6
def D(t):return F(t)-F(t//2)
def K(i):return D(i//3)+D(i//2)-5*D(i//6)
TABLE=tuple(K(i) for i in range(72))
def weights(h):
    w=[1]*(h+1)
    primes=[True]*(h+1)
    for p in range(2,h+1):
        if primes[p]:
            for i in range(p,h+1,p):
                w[i]*=-1
                primes[i]=False
            for i in range(p*p,h+1,p*p):w[i]=0
    return {i:w[i] for i in range(1,h+1) if w[i] and i%2 and i%3}
def rows(x):
    h=math.isqrt(3*x)
    ws=weights(h)
    for d,u in ws.items():
        yield d,[a for e,v in ws.items() if d<e and d*e>h and (a:=u*v*TABLE[(6*x//(d*e))%72])]
