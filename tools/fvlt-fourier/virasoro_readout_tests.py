from collections import defaultdict
from fractions import Fraction
from math import gcd
import unittest

from engine import ToolError
from virasoro_readout import virasoro_readout


def polynomial_vacuum(m, keep):
    """Create degree-two monomials, then differentiate twice to read the constant."""
    pairs = [(i, m-i) for i in range(1, m) if keep(i) and keep(m-i)]
    terms = defaultdict(Fraction)
    for pair in pairs:
        terms[tuple(sorted(pair))] += Fraction(1, 2)
    result = Fraction(0)
    for i, j in pairs:
        for monomial, coefficient in terms.items():
            rest = list(monomial)
            if j in rest:
                first = coefficient * j * rest.count(j)
                rest.remove(j)
                result += first * i * rest.count(i) / 2
    return result


class VirasoroTests(unittest.TestCase):
    def test_720_vacuum_and_cutoff(self):
        for m, ambient, coprime in [(2,"1/2","1/2"), (3,"2","0"), (8,"42","7")]:
            for cutoff in (0,1,8,1024):
                report = virasoro_readout(m=m, cutoff=cutoff)
                self.assertEqual((report["ambient"], report["coprime"]), (ambient,coprime))
        self.assertEqual(virasoro_readout()["retained_ordered_pairs"], [[1,7],[7,1]])

    def test_independent_polynomial_vacuum(self):
        for N in (1,2,3,6,35,720):
            for m in range(15):
                row = virasoro_readout(N=N, m=m)
                self.assertEqual(Fraction(row["ambient"]), polynomial_vacuum(m, lambda _: True))
                self.assertEqual(Fraction(row["coprime"]), polynomial_vacuum(m, lambda j: gcd(j,N)==1))
                if N % 2 == 0 and m % 2:
                    self.assertEqual(row["coprime"], "0")

    def test_seven_leaves_then_returns(self):
        row = virasoro_readout("first_modes")
        for key, middle, coeff in (("L1_after_Lminus1",8,56),("Lminus1_after_L1",6,42)):
            path = row[key]
            self.assertEqual((path["middle_label"],path["through_complement"]), (middle,coeff))
            self.assertEqual((path["outward_coefficient"],path["outward_readout"]), (7,0))
        self.assertEqual((row["output_bin"],row["output_readout"],row["compressed_bracket"]),(7,14,0))

    def test_projection_and_cutoff_edges(self):
        for n in (1,2,3,720):
            for k in range(1,10):
                for cutoff in (0,1,k,k+1,k+2):
                    row = virasoro_readout("first_modes",N=n,label=k,cutoff=cutoff)
                    self.assertEqual(row["compressed_bracket"],row["compression_rhs"])
                    expected = (k*(k+1) if k<cutoff else 0) - (k*(k-1) if k-1<cutoff else 0)
                    self.assertEqual(row["ambient_bracket"],expected)
                    self.assertEqual(row["output_readout"],expected if gcd(k,n)==1 else 0)
                    self.assertEqual(row["output_bin"], k%n)

    def test_invalid_arguments(self):
        for args in ({"mode":"all_states"},{"N":0},{"m":True},{"m":513},{"label":7},
                     {"mode":"first_modes","m":8},{"mode":"first_modes","label":0},{"cutoff":-1}):
            with self.assertRaises(ToolError):
                virasoro_readout(**args)
