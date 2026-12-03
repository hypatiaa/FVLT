import cmath
import math
import unittest

from engine import ToolError
from walk_symmetry import walk_report


class WalkSymmetryTests(unittest.TestCase):
    def test_tilt_panel(self):
        r = walk_report(4, steps=4, s=0, tilt=1, conductor=4)
        self.assertEqual(r["before"], {"full": 0, "line": 0})
        self.assertEqual(r["after"], {"full": 4, "line": 2})
        self.assertEqual(r["display_endpoint_after"], [20, 0])

    def test_offset_screenshots(self):
        for phi3, phi1, n, expected in [(0,-24,696,4112/625), (0,24,744,4272/625), (352,0,368,1928/625)]:
            r = walk_report(720, phi1=phi1, phi3=phi3)
            self.assertEqual(r["effective_shell"], n)
            self.assertEqual(r["frequency_labels"], [n-1,n+1])
            self.assertEqual(r["residues"], [n-1,1])
            self.assertEqual(r["measurement"], "finite-window scores")
            self.assertAlmostEqual(r["after"]["full"], expected)
            self.assertAlmostEqual(walk_report(720, phi1=phi1, phi3=phi3, steps=n)["after"]["full"], 0)

    def test_signed_complex_phases(self):
        p = dict(N=12, steps=7, conductor=6, tilt=-0.25, s=1.5, t1=-2, t2=3)
        positive = walk_report(**p)
        mirror = walk_report(**p, n6=-1, alpha_amp=1)
        z = [j**(-0.25) * (cmath.exp(1j*math.pi*j*1.5*(-27)/144)
                            + cmath.exp(-1j*math.pi*j*1.5*(-21)/144)) for j in range(1,8)]
        modes = [sum(v*cmath.exp(-2j*math.pi*j*k/6) for j,v in enumerate(z,1))/7 for k in (1,5)]
        energy = sum(abs(c)**2 for c in modes)
        line = abs(sum(modes))**2/2
        for reading in (positive,mirror):
            self.assertAlmostEqual(reading["after"]["full"], energy)
            self.assertAlmostEqual(reading["after"]["line"], line)
        self.assertAlmostEqual(mirror["display_endpoint_after"][0], -12*sum(z).real)
        self.assertAlmostEqual(mirror["display_endpoint_after"][1], 12*sum(z).imag)

    def test_empty_and_one_step(self):
        for args in (dict(n6=0), dict(phi3=4)):
            self.assertIsNone(walk_report(4,**args)["after"])
        r = walk_report(4, steps=1)
        self.assertIsNone(r["before"])
        self.assertEqual(r["display_endpoint_before"], [2,0])
        self.assertEqual(walk_report(4, conductor=1, steps=2)["after"], {"full": 4,"line": 4})

    def test_validation(self):
        for kwargs in (dict(conductor=3), dict(tilt=float("nan")), dict(alpha_amp=5),
                       dict(steps=1001), dict(n6=False), dict(s=True), dict(phi3=5)):
            with self.assertRaises(ToolError):
                walk_report(4, **kwargs)


if __name__ == "__main__":
    unittest.main()
