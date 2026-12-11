"""Rebuild the X=395 policy-3 fixture with exact integer arithmetic."""

from fractions import Fraction
from math import gcd, isqrt, prod


def factors(n):
    result = []
    for p in range(2, isqrt(n) + 1):
        while n % p == 0:
            result.append(p)
            n //= p
    if n > 1:
        result.append(n)
    return result


def moebius(n):
    ps = factors(n)
    return (-1) ** len(ps) if len(ps) == len(set(ps)) else 0


X = 395
active = [q for q in range(1, X + 1) if gcd(q, 6) == 1 and moebius(q)]
offset = sum(q <= X // 2 for q in active) % 2
band = [q for q in active if q > X // 2]
paired = band[offset:]
shells = list(zip(paired[::2], paired[1::2]))
positive, negative = (391, 395), (385, 389)
for edge, sign in ((positive, 1), (negative, -1)):
    assert edge in shells and all(moebius(q) == sign for q in edge)
    assert len(set(factors(edge[0])) ^ set(factors(edge[1]))) == 4
a, b = sorted((prod(positive), prod(negative)))
num, den = X * 1151**2, 10**6
assert max(0, (b - a) * den - num) ** 2 <= 4 * a * den * num
n = prod(positive) * negative[1]
phase = [Fraction(n % q, q) for q in positive + negative]
assert phase[:2] == [0, 0] and phase[3] == 0 and phase[2] != 0
print("X =", X, "prefix offset =", offset, "band sum =", sum(map(moebius, band)))
print("policy-3 edge", positive, negative, "ranks (4, 4)")
print("tick", n, "addresses mod one", [str(x) for x in phase])
