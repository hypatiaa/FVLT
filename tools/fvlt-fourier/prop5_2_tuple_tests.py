import json
from importlib.util import find_spec
import unittest
from pathlib import Path
from engine import ToolError
from prop5_2_tuple_inspector import prop5_2_tuple_inspector as inspect


class TupleInspectorTests(unittest.TestCase):
    def setUp(self):
        self.data = json.loads(Path(__file__).with_name("prop5_2_example.json").read_text())

    def test_weighted_hermitian_and_shared_completion(self):
        r = inspect(**self.data)
        self.assertEqual(r["first_arrow"]["image"]["values"], [[["0","1"]],[["0","2"]]])
        self.assertEqual(r["weighted_gram"]["status"], "equal")
        self.assertEqual(r["adjoint_return"]["status"], "equal")
        self.assertEqual(r["gc2_kernel_implication"]["status"], "holds")
        self.assertTrue(r["completion"]["extends_to_basis"])
        self.assertEqual(r["completion"]["vectors"]["cols"], ["y1","extra"])

    def test_off_marked_source_test_detects_error(self):
        # <y,Dy> vanishes for y=e1, but <e2,Dy> does not.
        self.data["marked"]["values"] = [[1],[0]]
        self.data["comparison"]["values"][1][0] = "1/3"
        r = inspect(**self.data)
        delta = r["weighted_gram"]["first_difference"]
        self.assertEqual((delta["row"],delta["column"],delta["rhs"]), ("v","y1",["2/3","0"]))
        self.assertEqual(r["adjoint_return"]["status"], "equal")

    def test_gc2_counterexample(self):
        self.data["chain_current"]["values"] = [[0,0]]
        r = inspect(**self.data)
        self.assertEqual(r["gc2_kernel_implication"]["status"], "fails")
        self.assertEqual(r["gc2_kernel_implication"]["first_counterexample_marked_coefficients"], [["1","0"]])

    def test_misordered_basis(self):
        self.data["arrow"]["cols"].reverse()
        with self.assertRaises(ToolError):
            inspect(**self.data)

    def test_partial_data(self):
        r = inspect(marked=self.data["marked"])
        self.assertEqual(r["weighted_gram"]["status"], "missing_inputs")
        self.assertIn("comparison", r["weighted_gram"]["missing"])

    def test_dependent_tuple(self):
        self.data["marked"] = {"rows":["u","v"],"cols":["y1","y2"],"values":[[1,2],[0,0]]}
        r = inspect(**self.data)
        self.assertFalse(r["marked_independent"])
        self.assertFalse(r["completion"]["extends_to_basis"])
        self.assertTrue(r["first_arrow"]["injective_on_marked_span"])

    def test_return_separate_from_first_arrow(self):
        self.data["return_map"]["values"] = [[0,0],[0,0]]
        r = inspect(**self.data)
        self.assertFalse(r["return"]["injective_on_marked_span"])
        self.assertEqual(r["weighted_gram"]["status"], "equal")
        self.assertEqual(r["adjoint_return"]["status"], "unequal")

    def test_checks_forms_and_normalization(self):
        self.data["target_form"]["values"][0][1] = [0,1]
        with self.assertRaises(ToolError):
            inspect(**self.data)
        del self.data["target_form"]
        self.data["normalization"]["C"] = 0
        with self.assertRaises(ToolError):
            inspect(**self.data)


class LiuRouteTests(unittest.TestCase):
    def setUp(self):
        self.request = dict(mode="liu_first_arrow", context={
            "tuple": "control", "arrow": "A0", "twist": "trivial",
            "embedding": "i", "source": "synthetic control"},
            scale={"w0": 2, "B_xi": 3, "C": [0, 1]},
            pairs=[{"x": "x", "y": "y", "target_pair": [0, 1],
                    "comparison_pair": 6, "return_pair": [0, 1]}])

    def test_actual_route_without_coordinates(self):
        r = inspect(mode="liu_first_arrow")
        self.assertEqual(r["actual_first_arrow"], "open")
        self.assertEqual(r["weighted_gram"]["checked"], 0)
        self.assertIn("scale.C", r["missing_for_weighted_test"])
        self.assertEqual(r["weighted_gram"]["pairings_needed"], ["target_pair","comparison_pair"])

    def test_weighted_and_adjoint_scopes(self):
        self.request["pairs"] *= 12
        self.request["pairs"] = [dict(pair, x=f"x{i}") for i,pair in enumerate(self.request["pairs"])]
        self.request["pairs"][-1]["return_pair"] = 1
        r = inspect(**self.request)
        self.assertEqual(r["weighted_gram"]["checked"], 12)
        self.assertEqual(r["weighted_gram"]["status"], "equal_on_supplied_pairs")
        for key in ["adjoint_return","scaled_return"]:
            self.assertEqual(r[key]["first_difference"]["x"], "x11")
        self.assertEqual(r["actual_first_arrow"], "open")

    def test_partial_observations(self):
        del self.request["pairs"][0]["target_pair"]
        r = inspect(**self.request)
        self.assertEqual(r["weighted_gram"]["missing_pairs"][0]["fields"],["target_pair"])
        self.assertEqual(r["scaled_return"]["status"], "equal_on_supplied_pairs")
        del self.request["scale"]["C"]
        self.assertEqual(inspect(**self.request)["scaled_return"]["status"],"missing_inputs")

    @unittest.skipUnless(find_spec("sympy"), "optional number-field backend")
    def test_quadratic_multiplication_and_reducible_polynomial(self):
        self.request.update(minpoly=[-2,0,1], scale={"w0":1,"B_xi":1,"C":[0,1]},
                            pairs=[{"x":"x","y":"y","target_pair":2,"comparison_pair":[0,1]}])
        self.assertEqual(inspect(**self.request)["weighted_gram"]["status"], "equal_on_supplied_pairs")
        self.request["minpoly"] = [-1,0,1]
        with self.assertRaises(ToolError):
            inspect(**self.request)

    def test_reject_duplicate_pairs_and_mixed_modes(self):
        self.request["pairs"] *= 2
        with self.assertRaises(ToolError):
            inspect(**self.request)
        with self.assertRaises(ToolError):
            inspect(mode="liu_first_arrow", marked={})


if __name__ == "__main__":
    unittest.main()
