"""Regressions for finite phase images and the displayed coordinate chart."""
import cmath
from collections import Counter
from math import gcd, tau
import unittest

from engine import ToolError
from garcia_torus import garcia_phase_torus


class PhaseTorusTests(unittest.TestCase):
    def test_seven_chart_and_endpoint(self):
        chart = set()
        for a in range(7):
            for b in range(7):
                r = garcia_phase_torus(a=a, b=b)
                x, y, z = r["teeth"]
                chart.add((x, y))
                self.assertEqual(z, (-x-y) % 7)
        self.assertEqual(len(chart), 49)
        r = garcia_phase_torus()
        self.assertEqual(r["root_sum_terms"], [[2, 1], [6, 2]])
        root = cmath.exp(1j*tau/7)
        self.assertAlmostEqual(abs(complex(*r["sum_approx"]) - (root**2+2*root**6)), 0)

    def test_kernel_counts_against_enumeration(self):
        for q in range(2, 20):
            for g in range(1, q):
                if gcd(q, g) != 1:
                    continue
                r = garcia_phase_torus(q, g)
                tuples = Counter(tuple((a*u+b*pow(u,-1,q)) % q for u in r["units"])
                                 for a in range(q) for b in range(q))
                self.assertEqual(len(tuples), r["distinct_phase_tuples"])
                self.assertEqual(set(tuples.values()), {r["pairs_per_phase_tuple"]})
                self.assertEqual(all(sum(t)%q==0 for t in tuples), r["product_one_for_all_pairs"])

    def test_five_labelled_phases_and_gaussian_slice(self):
        r = garcia_phase_torus(11, 3, 1, 0)
        self.assertEqual(r["teeth"], [1, 3, 9, 5, 4])
        self.assertEqual(r["ambient_phase_circles"], 5)
        self.assertEqual(r["distinct_phase_tuples"], 121)
        self.assertEqual(sum(r["teeth"]) % 11, 0)

    def test_invalid_inputs(self):
        for args in [(15, 3), (1, 1), (62, 3), (7, 2, 7), (7, 2, True)]:
            with self.subTest(args=args), self.assertRaises(ToolError):
                garcia_phase_torus(*args)
