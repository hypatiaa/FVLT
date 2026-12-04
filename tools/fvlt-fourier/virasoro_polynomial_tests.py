import unittest

from engine import ToolError
from virasoro_readout import virasoro_readout


def term(coefficient, *labels):
    return {"coefficient": str(coefficient), "labels": list(labels)}


def trace(m, n, *terms, N=720):
    return virasoro_readout(mode="polynomial", m=m, n=n, state=list(terms), N=N)


class PolynomialCommutatorTests(unittest.TestCase):
    def test_bin_seven(self):
        row = virasoro_readout(mode="polynomial")
        self.assertEqual(row["L_m_after_L_n"], [term(56, 7)])
        self.assertEqual(row["L_n_after_L_m"], [term(42, 7)])
        self.assertEqual(row["commutator"], [term(14, 7)])
        self.assertEqual(row["output_readout"], [{"bin": 7, "coefficient": "14"}])

    def test_two_particle_cancellation(self):
        row = trace(1, -1, term(1, 4, 3))
        self.assertEqual(row["L_m_after_L_n"], [term(12, 2, 5), term(44, 3, 4)])
        self.assertEqual(row["L_n_after_L_m"], [term(12, 2, 5), term(30, 3, 4)])
        self.assertEqual(row["commutator"], [term(14, 3, 4)])
        self.assertEqual(row["output_readout"], [])

    def test_vacuum_and_repeated_labels(self):
        for m in (-32, -3, -2, 0, 1, 2, 3, 8, 32):
            row = trace(m, -m, term(1))
            coeff = virasoro_readout(m=abs(m))["ambient"]
            expected = "-" + coeff if m < 0 and coeff != "0" else coeff
            self.assertEqual(row["central_coefficient"], expected)
            self.assertEqual(row["commutator"], [] if coeff == "0" else [term(expected)])
        self.assertEqual(trace(2, -2, term(1, 1, 1))["commutator"], [term("17/2", 1, 1)])
        self.assertEqual(trace(2, -2, term(1, 0))["commutator"], [term("1/2", 0)])

    def test_exact_superposition_and_periodization(self):
        row = trace(1, -1, term("1/2", 7), term(1, 727), term(-1, 3, 4), term(1, 4, 3))
        self.assertEqual(row["commutator"], [term(7, 7), term(1454, 727)])
        self.assertEqual(row["output_readout"], [{"bin": 7, "coefficient": "1461"}])
        self.assertEqual(trace(1, -1, term(727, 7), term(-7, 727))["output_readout"], [])
        self.assertEqual(trace(1, -1, term(2, 6))["output_readout"], [])
        self.assertEqual(trace(1, -1)["commutator"], [])

    def test_all_signs_against_rhs(self):
        state = (term("2/3", 0, 1, 1), term(-1, 4), term(3), term(1, 2, 3))
        for m in range(-5, 6):
            for n in range(-5, 6):
                with self.subTest(m=m, n=n):
                    self.assertTrue(trace(m, n, *state)["agrees"])
        self.assertEqual(trace(2, -1, term(1, 3))["commutator"], [term(9, 2)])

    def test_invalid_and_over_budget(self):
        for args in ({"n": 33}, {"m": -33}, {"cutoff": 8}, {"label": 7},
                     {"state": [term("2/0")]}, {"state": [term(1, -1)]},
                     {"state": [term(1, True)]}, {"state": [{}]}, {"state": [term(1)] * 17},
                     {"state": [term(1, *range(13))]},
                     {"m": -32, "n": -31, "state": [term(1, k) for k in range(100, 116)]}):
            with self.subTest(args=args), self.assertRaises(ToolError):
                virasoro_readout(mode="polynomial", **args)
        with self.assertRaises(ToolError):
            virasoro_readout(mode="vacuum", m=-1)
