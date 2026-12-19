#!/usr/bin/env python3
"""Independent integer arithmetic checks; no Lean, floating point, or external input."""
from math import gcd, isqrt, prod
from fractions import Fraction as F
from functools import lru_cache
Y = 92149
S = 10**48
PUBLISHED_LO = -288989263793060282176549742110499089299474792665
PUBLISHED_HI = -288989263793060087905784590731679120390206058112
B = 10**24
R = 10**9

def ceildiv(a,b): return -((-a)//b)

def sieve(n):
    mu = [1]*(n+1); mu[0]=0
    factors = [[] for _ in range(n+1)]
    for p in range(2,n+1):
        if factors[p]: continue
        for j in range(p,n+1,p):
            mu[j] = -mu[j]; factors[j].append(p)
        for j in range(p*p,n+1,p*p): mu[j]=0
    return mu,factors

def cutoff(K,D=150):
    # A positive integer K, delta=1/D. Exact first integer on the large branch.
    A=D*K
    n=A*A+8*D
    def test(x): return x>4*D and (x-4*D)**2>A*A*x
    assert test(n) and not test(n-1)
    return n

def build_weight_certificate(y, mu, fac):
    """Rows: f(a)=2^omega(a) on squarefree, six-coprime support, else 0.
    For the coprime bound use inclusion-exclusion on the divisors of b.
    Prefix arrays indexed by quotient, and half-open integer ranges.
    Integer upper weights R/sqrt(b) are ceil(R^2/floor(R sqrt b)).
    """
    f=[0]+[(1<<len(fac[i])) if mu[i] and gcd(i,6)==1 else 0 for i in range(1,y+1)]
    pref=[0]
    for v in f[1:]: pref.append(pref[-1]+v)
    # Divisor-indexed prefix tables, lazily built only when needed.
    @lru_cache(None)
    def mult_pref(d):
        a=[0]; z=0
        for i in range(d,y+1,d): z+=f[i]; a.append(z)
        return a
    totals=[0,0,0,0] # weighted reciprocal sqrt sums, with/without gcd, and unweighted count surrogate
    active_b=0
    rows=[]
    for b in range(1,y+1):
        if not f[b]: continue
        active_b+=1
        low=b//2; high=b-1
        all_weight=pref[high]-pref[low]
        cop_weight=0
        divs=[(1,1)]
        for p in fac[b]: divs += [(d*p,-sign) for d,sign in divs]
        for d,sign in divs:
            a=mult_pref(d)
            cop_weight+=sign*(a[high//d]-a[low//d])
        assert 0<=cop_weight<=all_weight
        # ceil(R^2 / floor(R sqrt b)) >= R/sqrt(b)
        root=isqrt(b*R*R)
        w=ceildiv(R*R,root)
        assert w*w*b>=R*R
        totals[0]+=4*f[b]*all_weight*w
        totals[1]+=4*f[b]*cop_weight*w
        totals[2]+=4*f[b]*all_weight
        totals[3]+=4*f[b]*cop_weight
        rows.append((b,all_weight,cop_weight,w))
    return totals,rows

def coeff_enclosure(y,mu,fac):
    """Independent per-row inclusion-exclusion with directed integer endpoints.
    Does not use the published moving-window update algorithm.
    """
    wlo=[0]*(y+1); whi=wlo.copy(); zlo=wlo.copy(); zhi=wlo.copy()
    for a in range(1,y+1):
        if not mu[a] or gcd(a,6)!=1: continue
        n=mu[a]*prod(fac[a])*B; d=prod(p+1 for p in fac[a])
        wlo[a]=n//d; whi[a]=ceildiv(n,d)
        zlo[a]=n//(2*a*d); zhi[a]=ceildiv(n,2*a*d)
    @lru_cache(None)
    def prefixes(d):
        arrays=[[0] for _ in range(4)]; acc=[0]*4
        for a in range(d,y+1,d):
            for j,v in enumerate((wlo[a],whi[a],zlo[a],zhi[a])):
                acc[j]+=v; arrays[j].append(acc[j])
        return arrays
    L=H=0
    for b in range(1,y+1):
        if not mu[b] or gcd(b,6)!=1: continue
        divs=[(1,1)]
        for p in fac[b]: divs += [(d*p,-sgn) for d,sgn in divs]
        lo=hi=0
        for d,sgn in divs:
            pref=prefixes(d); l=(b//2)//d; u=(b-1)//d
            a,c,e,f=(v[u]-v[l] for v in pref)
            # interval sum(w(a))/b - sum(w(a)/(2a))
            qlo=a//b-f; qhi=ceildiv(c,b)-e
            if sgn==1: lo+=qlo; hi+=qhi
            else: lo-=qhi; hi-=qlo
        products=(lo*wlo[b],lo*whi[b],hi*wlo[b],hi*whi[b])
        L+=min(products); H+=max(products)
    return L,H

def direct_coeff(y,mu,fac):
    w=[F(0)]*(y+1)
    for a in range(1,y+1):
        if mu[a] and gcd(a,6)==1: w[a]=F(mu[a]*prod(fac[a]),prod(p+1 for p in fac[a]))
    return sum((w[a]*w[b]*(F(1,b)-F(1,2*a)) for b in range(1,y+1) if w[b] for a in range(b//2+1,b) if w[a] and gcd(a,b)==1),F(0))

def test_small(mu,fac):
    # exact prefix discrepancy for six, on all integer & fractional sample points
    for q in range(0,6*60+1):
        t=F(q,10); n=q//10
        v=2*(n//6)+(n%6>=1)+(n%6>=5)
        assert abs(v-t/3)<=F(2,3)
    # Rational enclosure for zeta(2), using floor/ceil at scale 10^18
    # and the elementary 1/M upper bound for the remaining tail.
    M=2000; Z=10**18
    zlo=F(sum(Z//(i*i) for i in range(1,M+1)),Z)
    zhi=F(sum(ceildiv(Z,i*i) for i in range(1,M+1)),Z)+F(1,M)
    assert zlo>0
    # Compare exact interval sum to brute force squarefree counts; test coprime discrepancy.
    for m in (6,30,42,210,330,2310,30030):
        ps=[p for p in (2,3,5,7,11,13,17) if m%p==0]
        dm=prod(F(p-1,p) for p in ps); E=F(2,3)*2**(len(ps)-2)
        rho_factor=prod(F(p,p+1) for p in ps)
        rho_lo=rho_factor/zhi; rho_hi=rho_factor/zlo
        for j in range(1,201):
            t=F(j,3); n=t.numerator//t.denominator
            c=sum(gcd(k,m)==1 for k in range(1,n+1))
            assert abs(c-t*dm)<=E
            H=isqrt(n)
            q=sum(mu[h]*sum(gcd(k,m)==1 for k in range(1,n//(h*h)+1)) for h in range(1,H+1) if gcd(h,m)==1)
            assert q==sum(mu[k]!=0 and gcd(k,m)==1 for k in range(1,n+1))
            if t>=1:
                maxerr=max(abs(q-t*rho_lo),abs(q-t*rho_hi))
                assert maxerr**2<=F(2**len(ps),3)**2*t
    # Validate exact reduced reindex on small N.
    for n in (0,1,6,35,69,100,145,216):
        for y in (1,7,19,35):
            direct=sum(2*mu[q]*mu[r] for q in range(n//2+1,n+1) for r in range(q+1,n+1) if gcd(q*r,6)==1 and r//gcd(q,r)<=y)
            reduced=sum(2*mu[a]*mu[b]*sum(mu[d]**2 for d in range(n//(2*a)+1,n//b+1) if gcd(d,6*a*b)==1) for b in range(1,y+1) for a in range(b//2+1,b) if gcd(a,b)==1 and gcd(a*b,6)==1)
            assert direct==reduced
    for y in (1,7,19,34,35,67,100,127):
        totals,rows=build_weight_certificate(y,mu,fac)
        for b,wa,wc,w in rows:
            f=lambda a: (1<<len(fac[a])) if mu[a] and gcd(a,6)==1 else 0
            assert wa==sum(f(a) for a in range(b//2+1,b))
            assert wc==sum(f(a) for a in range(b//2+1,b) if gcd(a,b)==1)
        l,h=coeff_enclosure(y,mu,fac)
        v=direct_coeff(y,mu,fac)
        assert F(l,S)<=v<=F(h,S)
    print('small tests PASS')

def main():
    mu,fac=sieve(Y)
    test_small(mu,fac)
    assert 6*Y*Y==50948629206
    assert prod([2,3,5,7,11,13,17,19,23,29,31])==200560490130>6*Y*Y
    assert (304-1)**2<Y<=304**2
    margin=-F(1,6)-F(3*PUBLISHED_HI,5*S)
    assert margin>F(1,149)>F(1,150)
    print('margin lower rational:',margin)
    L,H=coeff_enclosure(Y,mu,fac)
    print('independent T enclosure:',L,H,S)
    assert L==PUBLISHED_LO and H==PUBLISHED_HI
    totals,rows=build_weight_certificate(Y,mu,fac)
    print('weighted totals:', totals, 'scale:',R, 'active b:',len(rows))
    assert totals==[65132387750159072,54383466611638624,15140016432,12634611440]
    assert len(rows)==28007
    alt=[0,0]
    for b,wa,wc,w in rows:
        q=isqrt(R*R//b)+1
        assert q*q*b>R*R
        f=1<<len(fac[b]); alt[0]+=4*f*wa*q; alt[1]+=4*f*wc*q
    assert alt==[65132387750158512,54383466611638064]
    assert ceildiv(4*alt[1],3*R)==72511289
    print('alternative reciprocal-root totals:',alt)
    # Baseline uses published ratio_budget and uniform_squarefree (C=12,W=1024).
    K0=48*1024*Y*304
    # Direct sieve C=1/3 restricted to 6|m, same ratio_budget row cardinality.
    K1=ceildiv(4*1024*Y*304,3)
    # Weighted version using published sieve or direct sieve; exact rational upward rounding.
    vals=[('published max weight',K0),('direct max weight',K1),
          ('published weighted (no coprime filter)',ceildiv(48*totals[0],R)),
          ('published weighted (exact coprime filter)',ceildiv(48*totals[1],R)),
          ('direct weighted (no coprime filter)',ceildiv(4*totals[0],3*R)),
          ('direct weighted (exact coprime filter)',ceildiv(4*totals[1],3*R))]
    for name,K in vals:
        print(name,'K=',K,'N150=',cutoff(K),'N149=',cutoff(K,149))
    assert vals[-1][1]==72511289
    assert cutoff(72511289)==118302458229934223700
    assert cutoff(72511289,149)==116730350007234208913
    print('all tests PASS')
if __name__=='__main__': main()
