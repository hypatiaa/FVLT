"""Exact squarefree-prime-wheel grouping of the coprime-to-six Möbius band."""

import argparse
import csv
from math import isqrt, prod
import sys

import numpy as np


def primes_up_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00" * min(2, len(sieve))
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p * p
            sieve[start::p] = b"\x00" * ((limit - start) // p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def band_blocks(x, primes):
    for lo in range(x // 2 + 1, x + 1, 500_000):
        hi = min(lo + 500_000, x + 1)
        n = np.arange(lo, hi, dtype=np.int64)
        rest = n.copy()
        mu = ((n % 2 != 0) & (n % 3 != 0)).astype(np.int8)
        for p in primes:
            first = (-lo) % p
            rest[first::p] //= p
            mu[first::p] *= -1
            mu[(-lo) % (p*p)::p*p] = 0
        mu[rest > 1] *= -1
        active = mu != 0
        yield n[active], mu[active]


class OrbitCounter:
    def __init__(self, x, name, wheel):
        self.x = x
        self.name = name
        self.wheel = wheel
        self.b = prod(wheel)
        self.small_limit = isqrt(x)
        self.record_limit = max(x // min(wheel), self.small_limit)
        self.positive = np.zeros(self.record_limit + 1, dtype=np.int32)
        self.negative = np.zeros_like(self.positive)
        self.large_singletons = 0
        self.large_signed = 0
        self.singleton_band_mass = 0
        self.singleton_band_signed = 0
        self.support = 0

    def update(self, n, mu):
        core = n // np.gcd(n, self.b)
        tracked = core <= self.record_limit
        plus = mu == 1
        np.add.at(self.positive, core[tracked & plus], 1)
        np.add.at(self.negative, core[tracked & ~plus], 1)
        self.large_singletons += int((~tracked).sum())
        self.large_signed += int(mu[~tracked].sum())
        band_singletons = core > self.x // 2
        self.singleton_band_mass += int(band_singletons.sum())
        self.singleton_band_signed += int(mu[band_singletons].sum())
        self.support += len(n)

    def row(self):
        pos, neg = self.positive, self.negative
        net = pos - neg
        removed = 2 * int(np.minimum(pos, neg).sum())
        grouped_l1 = int(np.abs(net).sum()) + self.large_singletons
        assert self.support - removed == grouped_l1
        small_mask_end = self.small_limit + 1
        small_signed = int(net[:small_mask_end].sum())
        small_l1 = int(np.abs(net[:small_mask_end]).sum())
        total = int(net.sum()) + self.large_signed
        assert self.singleton_band_mass <= grouped_l1
        return [self.x, self.name, self.b, self.support, total,
                int(((pos > 0) & (neg > 0)).sum()), removed, grouped_l1,
                self.singleton_band_mass, self.singleton_band_signed,
                small_signed, small_l1, total - small_signed]


def wheels_at(x, primes):
    yield "5005 (eligible 30030)", [5, 7, 11, 13]
    yield "665", [5, 7, 19]
    prefix, product = [], 1
    for p in primes:
        if p < 5:
            continue
        if product * p > x:
            break
        prefix.append(p)
        product *= p
    if prefix:
        yield "prime prefix (B≤X)", prefix


def main(xs):
    output = csv.writer(sys.stdout, lineterminator="\n")
    output.writerow(["X", "wheel", "B", "band_support", "V", "mixed_orbits",
                     "removed_terms", "grouped_l1", "singleton_band_mass",
                     "singleton_band_signed", "small_core_signed",
                     "small_core_l1", "large_core_signed"])
    for x in xs:
        primes = primes_up_to(isqrt(x))
        rows = []
        # One wheel's arrays are live at a time, including at the excursion peak.
        for name, wheel in wheels_at(x, primes):
            counter = OrbitCounter(x, name, wheel)
            for n, mu in band_blocks(x, primes):
                counter.update(n, mu)
            rows.append(counter.row())
            del counter
        assert len({(r[3], r[4]) for r in rows}) == 1
        output.writerows(rows)
        sys.stdout.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("X", nargs="*", type=int,
                        default=[10_000, 100_000, 1_000_000, 10_000_000, 73_791_943])
    args = parser.parse_args()
    if min(args.X) < 25:
        parser.error("use cutoffs at least 25")
    main(args.X)
