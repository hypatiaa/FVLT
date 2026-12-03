import unittest
from fractions import Fraction
from itertools import product

from split_iwahori import split_cartan_report


class SplitGLTests(unittest.TestCase):
    def test_direct_matrix_counts(self):
        for p, depth, delta in [(2, 3, 2), (3, 2, 1), (5, 1, 1)]:
            modulus = p**depth
            counts = dict(compact_group=0, iwahori=0, pro_unipotent_iwahori=0)
            intersection = 0
            for a, b, c, d in product(range(modulus), repeat=4):
                if (a*d - b*c) % p == 0:
                    continue
                counts["compact_group"] += 1
                if c % p:
                    continue
                counts["iwahori"] += 1
                counts["pro_unipotent_iwahori"] += int(a % p == d % p == 1)
                # t^-1 g t has entries a, b/p^delta, c*p^delta, d.
                intersection += int(b % p**delta == 0)
            out = split_cartan_report(p, [delta, 0], depth)
            self.assertEqual(out["quotient_counts"], counts)
            self.assertEqual(out["volumes"]["iwahori_intersect_cartan_conjugate"],
                             str(Fraction(intersection, counts["compact_group"])))

    def test_central_translation_and_negative_root(self):
        for p in [2, 3, 5, 7, 11, 9239]:
            r = split_cartan_report(p, [-2, -2, -2], 1)
            self.assertEqual(r["volumes"]["iwahori_cartan_double_coset"], r["volumes"]["iwahori"])
            self.assertEqual(r["iwahori_double_coset_right_cosets"], 1)
        r = split_cartan_report(7, [2, 1, -1], 2)
        self.assertEqual(r["translation_length"], 6)
        self.assertEqual(r["root_spaces"][-2]["valuation_shift"], -3)
        self.assertEqual(r["root_spaces"][-2]["additive_scale_factor"], "343")

    def test_rank_one_and_invalid_inputs(self):
        r = split_cartan_report(5, [-4], 3)
        self.assertEqual(r["quotient_counts"]["compact_group"], 100)
        self.assertEqual(r["volumes"]["pro_unipotent_iwahori"], "1/4")
        self.assertFalse(r["root_spaces"])
        for args in [(9, [1], 1), (True, [1], 1), (3, [0, 1], 1),
                     (3, [False], 1), (3, [], 1), (11, [1]*32, 32)]:
            with self.assertRaises(ValueError):
                split_cartan_report(*args)


if __name__ == "__main__":
    unittest.main()
