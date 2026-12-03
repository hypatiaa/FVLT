"""Independent finite lift census for the Gaussian hyperbolic plane."""
from itertools import product
import unittest


def hyperbolic_reduction(p, level):
    """Return group order and image modulo p by counting ordered hyperbolic bases."""
    q = p**level
    ring = list(product(range(q), repeat=2))
    # The table stores conjugate(z)*w in the basis (1,i).
    pair = [[((x*r+y*s) % q, (x*s-y*r) % q) for r,s in ring] for x,y in ring]
    isotropic = [(a,c) for a,c in product(range(len(ring)), repeat=2)
                 if 2*pair[a][c][0] % q == 0]
    residues = [(x % p, y % p) for x,y in ring]
    image = set()
    order = 0
    for a,c in isotropic:
        for b,d in isotropic:
            re, im = pair[a][d]
            other_re, other_im = pair[c][b]
            if (re+other_re) % q == 1 and (im+other_im) % q == 0:
                # The columns have Gram matrix [[0,1],[1,0]], hence form a basis.
                order += 1
                image.add((residues[a], residues[b], residues[c], residues[d]))
    return order, image


class HyperbolicLiftTests(unittest.TestCase):
    def test_dyadic_reduction(self):
        order_2, mod_2 = hyperbolic_reduction(2, 1)
        order_4, image = hyperbolic_reduction(2, 2)
        self.assertEqual((order_2, order_4, len(image)), (48, 768, 12))
        self.assertLess(image, mod_2)
        # Lifts of the first column of [[1,0],[1,1]] have norm
        # 2 Re(conj(1+2a)*(1+2c)) = 2 mod 4. No lift is isotropic.
        witness = ((1,0), (0,0), (1,0), (1,0))
        self.assertIn(witness, mod_2)
        self.assertNotIn(witness, image)

    def test_odd_reduction(self):
        order_3, mod_3 = hyperbolic_reduction(3, 1)
        order_9, image = hyperbolic_reduction(3, 2)
        self.assertEqual((order_3, order_9, len(image)), (96, 7776, 96))
        self.assertEqual(image, mod_3)


if __name__ == "__main__":
    unittest.main()
