import json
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


if __name__ == "__main__":
    unittest.main()
