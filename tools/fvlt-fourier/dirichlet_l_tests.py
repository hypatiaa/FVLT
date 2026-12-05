"""Regression checks for the Sage-backed conductor-four tool."""
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from decimal import Decimal
from unittest.mock import patch

from dirichlet_l import _sage_command, dirichlet_l_function
from engine import ToolError


def have_sage():
    try:
        _sage_command()
        return True
    except ToolError:
        return False


def value(pair):
    return complex(float(pair["re"]), float(pair["im"]))


class Chi4InputTests(unittest.TestCase):
    def test_invalid(self):
        for kwargs in ({"cutoffs": [True]}, {"cutoffs": []}, {"cutoffs": [100001]},
                       {"precision_bits": 40}, {"s_im": float("nan")}, {"character": "chi3"}):
            with self.subTest(kwargs=kwargs), self.assertRaises(ToolError):
                dirichlet_l_function(**kwargs)

    def test_missing_backend(self):
        with tempfile.TemporaryDirectory() as home, patch("dirichlet_l.Path.home", return_value=Path(home)), patch.dict(os.environ, {"FVLT_SAGE_PYTHON": ""}), patch("dirichlet_l.find_spec", return_value=None), patch("dirichlet_l.shutil.which", return_value=None):
            with self.assertRaises(ToolError) as cm:
                dirichlet_l_function()
            self.assertEqual(cm.exception.code, "SAGE_UNAVAILABLE")
            config = Path(home) / ".config/fvlt-fourier/sage-ssh-host"
            config.parent.mkdir(parents=True)
            config.write_text("sage-worker\n", encoding="ascii")
            self.assertEqual(_sage_command()[-2:], ["sage-worker", ".local/bin/fvlt-chi4-sage"])
            config.write_text("-bad-alias", encoding="ascii")
            with self.assertRaises(ToolError):
                _sage_command()


@unittest.skipUnless(have_sage(), "requires Sage or FVLT_SAGE_PYTHON")
class Chi4SageTests(unittest.TestCase):
    def test_principal3_band_and_pole(self):
        r = dirichlet_l_function(character="principal3", cutoffs=[100,1000,5000])
        self.assertEqual((r["modulus"], r["conductor"], r["values_mod_3"]), (3,1,[0,1,1]))
        self.assertAlmostEqual(value(r["L"]).real, 4*math.pi**2/27, places=14)
        self.assertEqual([row["M_chi"] for row in r["rows"]], [-4,-6,-13])
        self.assertEqual([row["coprime_six_band_V"] for row in r["rows"]], [-4,-6,-13])
        self.assertEqual([row["M_chi_half"] for row in r["rows"]], [-5,-11,-13])
        self.assertEqual([row["dyadic_increment"] for row in r["rows"]], [1,5,0])
        at_one = dirichlet_l_function(character="principal3", s_re=1, cutoffs=[3])
        self.assertEqual(at_one["L_status"], "simple_pole")
        self.assertEqual(at_one["pole_at_one_residue"], "2/3")
        for key in ["L","reciprocal_L","tail_bound_formula"]:
            self.assertIsNone(at_one[key])
        self.assertIsNone(at_one["rows"][0]["product_defect_abs"])
        self.assertNotIn("tail_bound_approx", at_one["rows"][0])
        near = dirichlet_l_function(character="principal3", s_re=Decimal("1.0000000000000000000000000000000000001"), cutoffs=[1])
        self.assertEqual(near["L_status"], "finite")
        self.assertAlmostEqual(float(near["L"]["re"])*1e-37, 2/3, places=14)

    def test_smoothed_principal(self):
        r = dirichlet_l_function(character="principal3", s_re=0.5, cutoffs=[3],
                                 smooth_scales=[100,1000,5000])
        self.assertEqual(r["comparison"], "finite_diagnostic")
        for row, expected in zip(r["smoothed"]["rows"], ["-5.045969148129","-9.184761470561","-12.109896147776"]):
            lo, hi = map(Decimal, row["W_interval"])
            pl, ph = map(Decimal, row["finite_prefix_interval"])
            self.assertLessEqual(lo, pl)
            self.assertLessEqual(pl, ph)
            self.assertLessEqual(ph, hi)
            self.assertEqual(round(lo,12), Decimal(expected))
            self.assertEqual(round(hi,12), Decimal(expected))
            self.assertGreater(Decimal(row["geometric_tail_upper"]), 0)

    def test_catalan_and_dyadic_convention(self):
        r = dirichlet_l_function(cutoffs=[10, 1, 3, 10])
        self.assertEqual(r["values_mod_4"], [0, 1, 0, -1])
        self.assertAlmostEqual(value(r["L"]).real, 0.915965594177219, places=14)
        self.assertEqual(r["rows"][0], r["rows"][-1])
        self.assertEqual([(row["M_chi"], row["betaMertensIncrement"]) for row in r["rows"][:3]],
                         [(2, 1), (1, 1), (2, 1)])
        for row in r["rows"]:
            self.assertLessEqual(float(row["reciprocal_error_abs"]), float(row["tail_bound_approx"]))
        self.assertAlmostEqual(value(r["rows"][0]["weighted_mobius_sum"]).real,
                               1 + 1/9 - 1/25 + 1/49, places=14)

    def test_boundary_and_complex_cutoff(self):
        r = dirichlet_l_function(s_re=1, cutoffs=[1])
        self.assertAlmostEqual(value(r["L"]).real, math.pi/4, places=14)
        self.assertIsNone(r["reciprocal_L"])
        r = dirichlet_l_function(s_re=0.5, s_im=3, cutoffs=[10])
        row = r["rows"][0]
        s = 0.5 + 3j
        self.assertAlmostEqual(abs(value(row["weighted_mobius_sum"]) - (1 + 3**-s - 5**-s + 7**-s)), 0, places=14)
        self.assertNotIn("tail_bound_approx", row)
        self.assertEqual(r["comparison"], "finite_diagnostic")

    def test_mcp_stdio(self):
        messages = [("initialize", {"protocolVersion": "2025-06-18"}), ("tools/list", {}),
                    ("tools/call", {"name": "DirichletLFunction", "arguments": {"cutoffs": [3]}})]
        data = "\n".join(json.dumps({"jsonrpc":"2.0", "id":i, "method":m, "params":p})
                         for i,(m,p) in enumerate(messages,1))+"\n"
        proc = subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("mcp_server.py"))],
                              input=data, capture_output=True, text=True, check=True)
        _, listed, called = [json.loads(line)["result"] for line in proc.stdout.splitlines()]
        self.assertIn("DirichletLFunction", [t["name"] for t in listed["tools"]])
        self.assertFalse(called["isError"])
        self.assertEqual(called["structuredContent"]["rows"][0]["M_chi"], 2)
