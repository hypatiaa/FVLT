"""Illustrative complex arithmetic only. Requires mpmath."""
import mpmath as m
m.mp.dps=55
r,q,c=m.sqrt(3),2/m.sqrt(3),m.sqrt(2)
a=m.log(m.mpf(3)/2)
def factor(s):
    return (c-1)*r**s+q**s-c
def check(s):
    B=2*(r**s-1)**2-(r**s-q**s)**2
    cap=(q**(2*s)-1)*((a*s-1)*m.exp(a*s)+1)
    # Independent row integral in v, leaving powers of u or 1/u.
    J=(r**s-1)**2/s**2
    for lo,hi,upper,lower in [(1,q,('flat',r),('rec',m.mpf('1.5'))),
                             (q,m.mpf('1.5'),('rec',2),('rec',m.mpf('1.5'))),
                             (m.mpf('1.5'),r,('rec',2),('flat',1))]:
        def endpoint(kind,k):
            I=m.log(hi/lo) if kind=='rec' else (hi**s-lo**s)/s
            return k**s*I/s
        J+=(endpoint(*upper)-endpoint(*lower))
    assert abs(B)<m.mpf('1e-40') and abs(J*s*s-B-cap)<m.mpf('1e-40')
    assert abs(cap)>0
    print(*(m.nstr(z,14) for z in [s.real,s.imag,abs(B),abs(J*s*s)]))
best=m.mpf('0.85')
for k in range(1,5000):
    t=2*m.pi*k/m.log(r)
    if abs(factor(1+1j*t))>1.5:continue
    try:s=m.findroot(factor,1+1j*t,solver='newton',maxsteps=20)
    except (ValueError,ZeroDivisionError):continue
    if best<s.real<1 and s.imag>20:
        check(s)
        best=s.real
        if best>m.mpf('0.999'):break
assert best>m.mpf('0.99')
