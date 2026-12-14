"""Dyadic clipping of squarefree divisor faces."""
from fractions import Fraction
from math import gcd, isqrt, prod

from engine import ToolError, _require_int, arithmetic_sieve

PROPERTIES = {
    "primes": {"type": "array", "maxItems": 10, "uniqueItems": True,
               "items": {"type": "integer", "minimum": 2, "maximum": 1000000}},
    "x": {"type": "integer", "minimum": 0, "maximum": 2**53-1},
    "m": {"type": "integer", "minimum": 1, "maximum": 10**9},
    "cells": {"type": "boolean"},
    "band": {"type": "boolean", "description": "Enumerate the coprime-six band for x up to 500000."},
}


def divisors(primes):
    if not isinstance(primes, list) or len(primes) > 10:
        raise ToolError("INVALID_ARGUMENT", "Specify at most ten distinct primes")
    rows = [(1, 0)]
    seen = set()
    for p in primes:
        _require_int(p, "prime", 2, 1000000)
        if p in seen or any(p % i == 0 for i in range(2, isqrt(p)+1)):
            raise ToolError("INVALID_ARGUMENT", "Expected distinct primes")
        seen.add(p)
        rows += [(p*d, rank+1) for d, rank in rows]
    return rows


def mobius(n):
    sign = 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
        p += 1
    return -sign if n > 1 else sign


def band_counts(x, wheel):
    if x > 500000 or gcd(wheel, 6) != 1:
        raise ToolError("INVALID_ARGUMENT", "Band requires x ≤ 500000 and primes ≥ 5")
    mu = arithmetic_sieve(max(x, 1))[1]
    cores = {}
    mass = 0
    for n in range(x//2+1, x+1):
        if mu[n] and gcd(n, 6) == 1:
            core = n // gcd(n, wheel)
            cores[core] = cores.get(core, 0) + mu[n]
            mass += 1
    retained = sum(map(abs, cores.values()))
    return dict(mass=mass, retained=retained, loss=mass-retained, signed=sum(cores.values()),
                core_count=len(cores))


def crystal_clip(primes, x=None, m=1, cells=False, band=False):
    rows = sorted(divisors(primes))
    wheel = prod(primes)
    _require_int(m, "m", 1, 10**9)
    if x is None and (m != 1 or band):
        raise ToolError("INVALID_ARGUMENT", "Supply x for a core or band")
    events = {}
    for d, rank in rows:
        for k, delta in ((2, 1), (1, -1)):
            events.setdefault(Fraction(1, k*d), [0, 0])[rank % 2] += delta
    even = odd = 0
    mass = loss = left = Fraction(0)
    intervals = []
    for right, (de, do) in sorted(events.items()):
        # The cell (left, right] still uses the counts before this event.
        if even + odd:
            mass += (right-left)*(even+odd)
            loss += (right-left)*2*min(even, odd)
            if cells:
                intervals.append([str(left), str(right), even, odd])
        even += de
        odd += do
        left = right
    result = dict(wheel=str(wheel), A=str(mass), J=str(loss), eta=str(loss/mass),
                  scope="Fixed-block geometry. Uniform signed cancellation remains open.")
    if cells:
        result["cells"] = intervals
    for label, modulus in (("rank", None), ("parity", 2)):
        witness = next(([str(a), str(b)] for (a, i), (b, j) in zip(rows, rows[1:])
                        if b < 2*a and i != j and (not modulus or (i-j) % modulus)), None)
        result[label+"_rigid"] = witness is None
        result[label+"_witness"] = witness
    if x is not None:
        _require_int(x, "x", 0, 2**53-1)
        active = [(d, r) for d, r in rows if m*d <= x < 2*m*d]
        even = sum(r % 2 == 0 for d, r in active)
        odd = len(active)-even
        signs = [mobius(m) * (-1)**r if gcd(m, d) == 1 else 0 for d, r in active]
        result["face"] = dict(x=x, m=m, divisors=[d for d, r in active], even=even, odd=odd,
                              parity_loss=2*min(even, odd), mobius_signs=signs,
                              signed=sum(signs), mobius_loss=sum(map(abs, signs))-abs(sum(signs)))
        if band:
            result["band"] = band_counts(x, wheel)
    return result
