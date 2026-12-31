"""Direct divisor sieve versus cofactor sums, using finite complex diagnostics."""
import cmath
from math import log, gcd, isclose

def trial(U,A,B):
    mu=[1]*(B+1)
    prime=[True]*(B+1)
    for p in range(2,B+1):
        if prime[p]:
            for m in range(p,B+1,p):
                prime[m]=False
                mu[m]*=-1
            for m in range(p*p,B+1,p*p):mu[m]=0
    partner=[0]*(B+1)
    partner[1]=1
    for d in range(1,min(U,B)+1):
        for m in range(d,B+1,d):partner[m]-=mu[d]
    M=B//(U+1)
    assert M*(U+1)<=B<(M+1)*(U+1)
    pairs=[(q,d) for q in range(1,M+1) for d in range(max(U,A//q)+1,B//q+1)]
    assert len(set(pairs))==len(pairs)
    recon=[0]*(B+1)
    for q,d in pairs:
        assert A<q*d<=B and d>U
        recon[q*d]+=mu[d]
    assert recon[A+1:]==partner[A+1:]
    for odd in (0,1):
        for t in (0,3,32,128):
            def wave(d):
                if gcd(d,6)>1:return 0j
                sign=-1 if odd and d%6==5 else 1
                return sign*cmath.exp(-1j*t*log(d))/d
            direct=sum(partner[m]*wave(m) for m in range(A+1,B+1))
            inner=[sum(mu[d]*wave(d) for d in range(max(U,A//q)+1,B//q+1)) for q in range(1,M+1)]
            expanded=sum(wave(q)*z for q,z in enumerate(inner,1))
            assert abs(direct-expanded)<1e-11
            V=max(map(abs,inner),default=0.)
            harm=sum(1/q for q in range(1,M+1) if gcd(q,6)==1)
            assert abs(direct)<=V*harm+1e-11
            print(U,A,B,M,odd,t,len(pairs),round(abs(direct),10),round(V*harm,10),sep=',')
print('U,A,B,Q,odd,t,pairs,partner_norm,sampled_inner_max_times_unit_harmonic')
for b in (899,900,901,5005,10000):trial(30,b//3,b)
for b in (30,31,154,155,156):trial(30,0,b)
