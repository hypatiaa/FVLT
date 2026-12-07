from collections import defaultdict
from math import gcd, isqrt

from sage.all import divisors, factor, moebius


def band_sum(x, forbidden=6):
    return sum(moebius(n) for n in range(x // 2 + 1, x + 1)
               if gcd(n, forbidden) == 1)


checks = 0
for X in [35, 37, 73, 100, 211, 599, 1024, 2500]:
    for B in [5, 35, 665, 5005, 85085]:
        direct = defaultdict(int)
        for n in range(X // 2 + 1, X + 1):
            if gcd(n, 6) == 1 and moebius(n):
                direct[n // gcd(n, B)] += moebius(n)
        rebuilt = {}
        for m in range(1, X + 1):
            if gcd(m, 6 * B) != 1 or not moebius(m):
                continue
            ds = [d for d in divisors(B) if X < 2 * m * d and m * d <= X]
            assert all(b % a for i, a in enumerate(ds) for b in ds[i + 1:])
            value = moebius(m) * sum(moebius(d) for d in ds)
            if value:
                rebuilt[m] = value
        assert {m: v for m, v in direct.items() if v} == rebuilt
        small = sum(v for m, v in rebuilt.items() if m <= isqrt(X))
        assert abs(small) <= isqrt(X) * len(divisors(B))
        allowed = [h for h in range(1, X + 1) if all(B % p == 0 for p, _ in factor(h))]
        assert band_sum(X, 6 * B) == sum(band_sum(X // h) for h in allowed)
        checks += 1
print(f"{checks} direct Möbius, orbit, antichain, and inverse checks passed")
