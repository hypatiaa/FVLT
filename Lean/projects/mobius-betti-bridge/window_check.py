"""Independent exact divisor-chain replay of the four signed strip rows."""
from functools import cache
from fractions import Fraction
from math import gcd, isqrt


@cache
def chain(n):
    if n == 1:
        return 1
    total = 1  # predecessor 1
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            total += chain(d)
            if d*d != n:
                total += chain(n//d)
    return -total


def sieve(limit):
    mu = [1]*(limit+1)
    composite = bytearray(limit+1)
    for p in range(2,limit+1):
        if composite[p]:
            continue
        for d in range(p,limit+1,p):
            composite[d] = 1
            mu[d] *= -1
        for d in range(p*p,limit+1,p*p):
            mu[d] = 0
    return mu


lo, hi = 6_494_029, 6_496_576
B = isqrt(lo)
assert B == isqrt(hi)
x = B//4
strip = range(39*x//40 + 1, x+1)
mu = sieve(hi//strip.start)
positive, negative = Fraction(0), Fraction(0)
for j in range(1, 5):
    pos_hits = neg_hits = 0
    for a in strip:
        for b in range(B+1, hi//(j*a)+1):
            sign = mu[a]*mu[b]
            if not sign:
                continue
            g = gcd(a,b)
            assert chain((a//g)*(b//g)) == sign
            hits = hi-max(lo,j*a*b)+1
            if sign == 1:
                pos_hits += hits
            else:
                neg_hits += hits
    positive += Fraction(pos_hits,j)
    negative += Fraction(neg_hits,j)
    print(j, pos_hits, neg_hits, pos_hits-neg_hits)
assert positive-negative == Fraction(-436199,3)
print("positive",positive,"negative",negative,"signed",positive-negative)
