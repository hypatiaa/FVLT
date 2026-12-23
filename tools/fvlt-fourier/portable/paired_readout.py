"""Paired binary and ternary Fourier readings. Exact turns precede rendering."""
from cmath import exp, pi
from fractions import Fraction as F
from math import isqrt


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def display(z):
    return [z.real, z.imag]


def reading(operation="pair", p=3, q=7, r=None, numerator=1, denominator=1):
    """Pair to symmetric triple, arbitrary prime triple with its centered residual, or 37a1 at good p. Spin s=numerator/denominator. Phasors use exp(+2*pi*i*t) (positive-angle turns, opposite sign to negative-sign forward DFT). Complex arrays are approximate [real,imaginary]."""
    for name, n, lo, hi in [('p',p,2,100000),('q',q,2,100000),('numerator',numerator,-10**9,10**9),
                             ('denominator',denominator,1,10**9),('r',2 if r is None else r,2,100000)]:
        if type(n) is not int or not lo <= n <= hi:
            raise ValueError('Invalid '+name)
    if not prime(p):
        raise ValueError('p must be prime')
    if operation == 'curve37':
        if p == 37:
            raise ValueError('37 is bad reduction. The good-prime polynomial does not apply.')
        ys = [0]*p
        for y in range(p):
            ys[(y*y+y)%p] += 1
        points = 1 + sum(ys[(x**3-x)%p] for x in range(p))
        t = p+1-points
        return dict(curve='37a1',p=p,points=points,binary_trace=t,determinant=p,
                    ternary_trace=t*t-p,power_sum_2=t*t-2*p,
                    inverse_euler_polynomial=[1,-t,p],lead_multiplier_if_removed=str(F(points,p)),
                    opposite_trace_multiplier=str(F(p+1+t,p)),scope='Exact local arithmetic only')
    if operation not in ('pair','triple') or not prime(q):
        raise ValueError('Use pair or triple with prime q')
    s = F(numerator,denominator)
    if operation == 'pair':
        if r is not None or (p+q)%2:
            raise ValueError('Pair requires an even total and no r')
        tri = [min(p,q),(p+q)//2,max(p,q)]
        spin = 3*s
    else:
        if r is None or not prime(r):
            raise ValueError('Triple requires a prime r')
        tri = sorted([p,q,r])
        spin = s
    def phase(t):
        return exp(2j*pi*float(t%1))
    def channel(labels,spin):
        turns = [spin*x/sum(labels) for x in labels]
        center = spin/len(labels)
        rel = [t-center for t in turns]
        return dict(labels=labels,total=sum(labels),spin=str(spin),turns=list(map(str,turns)),
                    center_turns=str(center),sum=display(sum(map(phase,turns))),
                    centered=display(sum(map(phase,rel))),
                    centered_gains=[(1+phase(t).real)/2 for t in rel])
    a,m,b = tri
    sym = a+b == 2*m
    result = dict(ternary=channel(tri,spin),prime_triple=prime(m),symmetric=sym,
                  binary=None,phase_convention='exp(+2*pi*i*t) positive-angle turn phasor (opposite sign to negative-sign forward DFT)',
                  scope='Exact turns. Floating phases and gains. Multiplicity retained.')
    if sym:
        result['binary'] = channel([a,b],spin/3)
        x,y = map(F,result['binary']['turns'])
        result['transport_exact'] = [2*x,x+y,2*y] == list(map(F,result['ternary']['turns']))
    return result


if __name__ == '__main__':
    import sys, json
    try:
        print(json.dumps(reading(**json.load(sys.stdin)), allow_nan=False))
    except (ValueError, TypeError) as exc:
        print(json.dumps(dict(error=str(exc))))
