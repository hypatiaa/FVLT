from check_cutoff import *
import csv
from collections import Counter
# Freeze cutoffs before evaluating full coefficient. Mask d>k inclusion-exclusion terms.
Y=400000
ks=(1,31,211)
mu,fac=sieve(Y)
def run():
    lows=[0]*4; highs=[0]*4
    wlo=[0]*(Y+1); whi=wlo.copy(); zlo=wlo.copy(); zhi=wlo.copy()
    for a in range(1,Y+1):
        if not mu[a] or gcd(a,6)!=1: continue
        n=mu[a]*a*B; d=prod(p+1 for p in fac[a])
        wlo[a]=n//d; whi[a]=ceildiv(n,d)
        zlo[a]=n//(2*a*d); zhi[a]=ceildiv(n,2*a*d)
    @lru_cache(None)
    def prefixes(d):
        arrays=[[0] for _ in range(4)]
        for a in range(d,Y+1,d):
            for j,v in enumerate((wlo[a],whi[a],zlo[a],zhi[a])):
                t=arrays[j];t.append(t[-1]+v)
        return arrays
    for b in range(1,Y+1):
        if mu[b] and gcd(b,6)==1:
            divs=[(1,1)]
            for p in fac[b]: divs += [(d*p,-sgn) for d,sgn in divs]
            for d,sgn in divs:
                arr=prefixes(d); l=(b//2)//d; u=(b-1)//d
                a,c,e,f=(v[u]-v[l] for v in arr)
                lo=a//b-f; hi=ceildiv(c,b)-e
                if sgn<0:lo,hi=-hi,-lo
                vals=lo*wlo[b],lo*whi[b],hi*wlo[b],hi*whi[b]
                i=sum(d>k for k in ks)
                lows[i]+=min(vals); highs[i]+=max(vals)
        if b>=92149:
            yield b,[(sum(lows[:j]),sum(highs[:j])) for j in range(1,5)]
# T=(pi^2/6) C ; classify using 3.14159 < pi < 3.14160
def margin(z):
    l,h=z
    if 36*h*10**10 < -314160**2*S:return 1
    if 36*l*10**10 > -314159**2*S:return 0
    return -1
if __name__=='__main__':
    stats=[Counter() for i in ks]; runs=[];last=None
    from math import pi
    with open('points.csv','w',newline='') as file:
        w=csv.writer(file);w.writerow(['height','k1','k31','k211','full','T_lo','T_hi'])
        for b,z in run():
            if b==92149:
                l,h=coeff_enclosure(b,mu,fac)
                assert z[-1][0]<=l<=h<=z[-1][1]
            m=margin(z[-1])
            if m!=last:runs.append((b,m));last=m
            if b>92149:
                for j in range(3):stats[j][margin(z[j]),m]+=1
            if b%1000==0 or b==runs[-1][0] or b==92149:w.writerow([b,*[3*(l+h)/S/pi**2 for l,h in z],*z[-1]])
    print(stats);print(len(runs),runs[:10],runs[-5:])
    with open('runs.csv','w',newline='') as file:csv.writer(file).writerows(runs)
    
    