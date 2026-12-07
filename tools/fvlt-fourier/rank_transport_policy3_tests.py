"""Check policy-3 receipt readouts and optional small native point replay."""

import shutil
import unittest

from rank_transport import rank_shell_transport
from rank_transport_policy3 import fresh_point


def run(cutoff, **kwargs):
    return rank_shell_transport(cutoff=cutoff, policy=3, operation="scaled_sqrt_cutoff", **kwargs)


class Policy3Tests(unittest.TestCase):
    def test_saved_points(self):
        # Hall deficiency, Hall allowance, absolute unpaid units, integer budget.
        expected = {
            179_851_282: (1655, 2036, 11884, 13410),
            201_677_873: (3429, 3698, 13124, 14201),
            250_000_000: (2433, 3601, 11137, 15811),
            250_000_001: (2433, 3601, 11137, 15811),
            255_000_000: (2659, 3763, 11550, 15968),
            258_284_003: (2729, 3741, 12023, 16071),
            259_573_633: (3031, 3926, 12530, 16111),
            260_000_000: (2806, 4019, 11271, 16124),
            275_000_000: (2652, 4015, 11129, 16583),
            300_000_000: (2756, 4363, 10890, 17320),
            325_000_000: (2848, 4254, 12401, 18027),
            350_000_000: (2981, 5109, 10194, 18708),
            400_000_000: (2341, 4653, 10750, 20000),
            450_000_000: (2264, 4754, 11252, 21213),
            500_000_000: (1824, 5470, 7775, 22360),
        }
        for cutoff, values in expected.items():
            with self.subTest(cutoff=cutoff):
                out = run(cutoff)
                optimum = out["optimum"]
                self.assertEqual((optimum["hall_deficiency"], optimum["hall_allowance"],
                                  optimum["absolute_unmatched"], out["sqrt_budget_floor"]), values)
                self.assertEqual(out["source"], "packaged verified policy-3 receipt")
                self.assertEqual(out["uniform_bound"], "open")
                if cutoff != 250_000_000:
                    self.assertEqual(out["verification"]["independent_segmented_hall_replay"]["status"], "PASS")
                self.assertTrue(out["within_sqrt"])

    def test_ratio_is_exact_and_reduced(self):
        out = run(259_573_633, radius_numerator=2302, radius_denominator=2000)
        self.assertEqual((out["radius"]["numerator"], out["radius"]["denominator"]), (1151, 1000))
        self.assertEqual((out["boundary"], out["signed_remainder"]), (-2, -406))
        self.assertGreater(out["optimum"]["matching_by_rank"]["10->8"], 0)

    @unittest.skipUnless(shutil.which("g++") or shutil.which("clang++"), "C++ compiler unavailable")
    def test_native_backend_at_small_cutoff(self):
        cutoff = 32_000
        native = fresh_point(cutoff, 1151, 1000)
        js = run(cutoff, recompute=True)
        for key in ("boundary", "signed_remainder", "sqrt_budget_floor", "within_sqrt", "source"):
            self.assertEqual(native[key], js[key])
        for key in ("hall_deficiency", "hall_allowance", "absolute_unmatched", "matched_pairs", "min_vertex_cover"):
            self.assertEqual(native["optimum"][key], js["optimum"][key])


if __name__ == "__main__":
    unittest.main()
