from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, isqrt
import unittest

from engine import ToolError
from signed_cofactor import FIXTURE_CUTOFFS, signed_cofactor


def factors(n):
    result = []
    for p in range(2, isqrt(n) + 1):
        while n % p == 0:
            result.append(p)
            n //= p
    if n > 1:
        result.append(n)
    return result


def direct_readout(x):
    """Independent small-cutoff reference using trial division and Decimal logs."""
    signs = [0] * (x + 1)
    mangoldt = [Decimal(0)] * (x + 1)
    active = [n for n in range(1, x + 1) if gcd(n, 6) == 1]
    for n in active:
        primes = factors(n)
        if len(set(primes)) == len(primes):
            signs[n] = (-1) ** len(primes)
        if primes and primes[0] == primes[-1]:
            mangoldt[n] = Decimal(primes[0]).ln()

    w = sum(signs[n] * Decimal(n).ln() for n in active if x < 2 * n)
    v = sum(signs[n] for n in active if x < 2 * n)
    result = {"V": v, "log_weighted_band": w}
    split = isqrt(x)
    for name, first, last in (("short", 1, split), ("long", split + 1, x), ("total", 1, x)):
        linear = Decimal(0)
        centered = Decimal(0)
        h = Fraction(0)
        comb_count = 0
        for d in active:
            sign = signs[d]
            if not first <= d <= last or not sign:
                continue
            row = [k for k in active if x < 2 * d * k and d * k <= x]
            prime_sum = sum(mangoldt[k] for k in row)
            linear += sign * (prime_sum - Decimal(x) / (2 * d))
            centered += sign * (prime_sum - 3 * len(row))
            h += Fraction(sign, d)
            comb_count += sign * len(row)
        result[name] = linear, centered, h, comb_count
    return result


class SignedCofactorTests(unittest.TestCase):
    def assert_contains(self, enclosure, value):
        self.assertLessEqual(Fraction(enclosure["lower"]), Fraction(value))
        self.assertLessEqual(Fraction(value), Fraction(enclosure["upper"]))

    def test_fresh_against_direct_trial_division(self):
        for x in (2, 10, 25, 35, 73, 125, 127, 1000):
            with self.subTest(x=x), localcontext() as context:
                context.prec = 70
                direct = direct_readout(x)
                result = signed_cofactor(x, mode="fresh")
                self.assertEqual(result["evidence"]["kind"], "fresh_computation")
                self.assertEqual(result["split_floor_sqrt_x"], isqrt(x))
                self.assertEqual(result["V"], direct["V"])
                self.assert_contains(result["log_weighted_band"], direct["log_weighted_band"])
                for part in ("short", "long", "total"):
                    linear, centered, h, count = direct[part]
                    self.assert_contains(result["ordinary"][part], linear)
                    self.assert_contains(result["comb_centered"][part], centered)
                    self.assert_contains(result["harmonic_weights"][part], h)
                    self.assertEqual(result["signed_comb_counts"][part], count)
                for check in result["comparison"].values():
                    self.assertTrue(check["contains_zero"])

    def test_published_landmarks_and_comparison(self):
        expected_v = (0, -3, -8, -4, -6, -26, -60, 86, 708, 0, -2739, 0, 726)
        for x, v in zip(FIXTURE_CUTOFFS, expected_v, strict=True):
            with self.subTest(x=x):
                result = signed_cofactor(x, mode="fixture")
                self.assertEqual(result["V"], v)
                self.assertEqual(result["evidence"]["kind"], "published_landmark")
                for check in result["comparison"].values():
                    self.assertTrue(check["contains_zero"])
        peak = signed_cofactor(73_791_943)
        for part, expected in {"short": 27746.97, "long": 21386.39, "total": 49133.36}.items():
            self.assert_contains(peak["ordinary"][part], expected)

    def test_fresh_and_fixture_enclosures_agree(self):
        for x in (1000, 100_000):
            with self.subTest(x=x):
                fresh = signed_cofactor(x)
                fixture = signed_cofactor(x, mode="fixture")
                self.assertEqual(fresh["V"], fixture["V"])
                for field in ("ordinary", "comb_centered", "harmonic_weights"):
                    for part in ("short", "long", "total"):
                        actual = fresh[field][part]
                        reference = fixture[field][part]
                        self.assert_contains(reference, actual["lower"])
                        self.assert_contains(reference, actual["upper"])

    def test_bounds(self):
        for x, mode in ((True, "auto"), (1, "auto"), (100_001, "fresh"),
                        (100_001, "auto"), (79, "fixture"), (2, "other")):
            with self.subTest(x=x, mode=mode), self.assertRaises(ToolError):
                signed_cofactor(x, mode)


if __name__ == "__main__":
    unittest.main()
