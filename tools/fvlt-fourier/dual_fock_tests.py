"""Regressions for the dual Fock CRT tool and its MCP/CLI entry points."""
from fractions import Fraction
from math import gcd
import json
from pathlib import Path
import subprocess
import sys
import unittest

import numpy as np

from dual_fock import dual_fock_crt
from engine import ToolError
from mcp_server import SERVER_VERSION


class DualFockTests(unittest.TestCase):
    def test_720_1001(self):
        r = dual_fock_crt(720, 1001, [[1, 1, 0]], [[1, 1, 0]])
        self.assertEqual(r["counts"], dict(top_bins=138240, negation_orbits=69120,
                                           factor_negation_orbits_sum=456))
        self.assertEqual([f["top_bins"] for f in r["factors"]], [192, 720])
        self.assertEqual(r["product"]["modes"], [
            dict(i=1, j=1, k=1721, re="1", im="0", conductor=720720)])
        self.assertEqual(r["product"]["top_energy"], "720720")
        self.assertEqual(r["additive"]["top_energy"], "0")
        self.assertEqual(r["additive"]["total_energy"], "1441440")

    def test_duplicates_cancellation_and_period_one(self):
        r = dual_fock_crt(1, 2, [[0, "1/2", 1], [0, "1/2", 0]],
                           [[0, -1, -1], [1, "2/3", "1/3"], [1, 0, "-1/3"]])
        self.assertEqual(r["additive"]["modes"], [
            dict(i=0, j=1, k=1, re="2/3", im="0", conductor=2)])
        self.assertEqual(r["additive"]["top_energy"], "8/9")
        self.assertEqual(r["product"]["top_energy"], "16/9")
        self.assertEqual(r["counts"]["negation_orbits"], 1)
        r = dual_fock_crt(1, 1, [[0, 3, 4]], [[0, -3, -4]])
        self.assertEqual(r["additive"]["nonzero_bins"], 0)
        self.assertEqual(r["product"]["top_energy"], "625")
        self.assertEqual(r["counts"]["negation_orbits"], 1)

    def test_direct_full_fft(self):
        for n1, n2 in ((1, 1), (1, 5), (8, 1), (2, 3), (4, 5), (7, 8)):
            rows = [[[k, str(Fraction(k-1, 3)), str(Fraction(k+2, 5))] for k in range(n)]
                    for n in (n1, n2)]
            r = dual_fock_crt(n1, n2, *rows, mode_limit=64)
            period = n1 * n2
            time = np.arange(period)
            signals = []
            for n, data in zip((n1, n2), rows):
                coefficients = [complex(Fraction(a), Fraction(b)) for _, a, b in data]
                signals.append((n * np.fft.ifft(coefficients))[time % n])
            for key, x in (("product", signals[0]*signals[1]), ("additive", signals[0]+signals[1])):
                result = r[key]
                self.assertFalse(result["modes_truncated"])
                expected = np.fft.fft(x)/period
                computed = np.zeros(period, dtype=complex)
                for m in result["modes"]:
                    computed[m["k"]] = complex(Fraction(m["re"]), Fraction(m["im"]))
                    self.assertEqual(m["conductor"], period // gcd(period, m["k"]))
                np.testing.assert_allclose(computed, expected, atol=1e-12, rtol=1e-12)
                top = [k for k in range(period) if gcd(period, k)==1]
                energy = period * sum(abs(expected[k])**2 for k in top)
                self.assertAlmostEqual(float(Fraction(result["top_energy"])), energy, places=9)

    def test_output_bounds_and_empty_signal(self):
        left = [[i, 1, 0] for i in range(720)]
        right = [[j, 1, 0] for j in range(1001)]
        r = dual_fock_crt(720,1001,left,right,mode_limit=2)
        for name in ("additive", "product"):
            self.assertEqual(len(r[name]["modes"]),2)
            self.assertTrue(r[name]["modes_truncated"])
        self.assertEqual(r["product"]["nonzero_top_bins"],138240)
        self.assertEqual(r["product"]["top_energy"],str(720720*138240))
        self.assertEqual(r["product"]["nonzero_bins"],720720)
        r = dual_fock_crt(720,1001,[],right,mode_limit=0)
        self.assertEqual(r["product"]["nonzero_bins"],0)
        self.assertEqual(r["product"]["total_energy"],"0")
        self.assertFalse(r["product"]["modes_truncated"])
        self.assertTrue(r["additive"]["modes_truncated"])

    def test_invalid_inputs(self):
        for args in ((6,4,[],[]), (0,5,[],[]), (True,5,[],[]), (1,1_000_001,[],[]),
                     (3,5,[[3,1,0]],[]), (3,5,[[0,0.5,0]],[]), (3,5,[[0,"3/0",0]],[]),
                     (3,5,[],[["1",1,0]]), (3,5,[],[],65), (3,5,[],[],-1)):
            with self.subTest(args=args), self.assertRaises(ToolError):
                dual_fock_crt(*args)

    def test_public_entry_points(self):
        root = Path(__file__).parent
        args = dict(n1=3, n2=4, modes1=[[1,1,"1/2"]], modes2=[[2,"-1/3",1]])
        expected = dual_fock_crt(**args)
        cli = subprocess.run([sys.executable,"-B",str(root/"cli.py"),"dual_fock_crt",
                              "--json",json.dumps(args)], text=True, capture_output=True, check=True)
        self.assertEqual(json.loads(cli.stdout),expected)
        requests = [
            dict(jsonrpc="2.0",id=1,method="initialize"),
            dict(jsonrpc="2.0",id=2,method="tools/list"),
            dict(jsonrpc="2.0",id=3,method="tools/call",params=dict(name="DualFockCRT",arguments=args)),
        ]
        server = subprocess.run([sys.executable,"-B",str(root/"mcp_server.py")],
                                input="".join(json.dumps(row)+"\n" for row in requests),
                                text=True,capture_output=True,check=True)
        init, listed, call = [json.loads(row)["result"] for row in server.stdout.splitlines()]
        self.assertEqual(init["serverInfo"]["version"],SERVER_VERSION)
        self.assertIn("DualFockCRT",{t["name"] for t in listed["tools"]})
        self.assertFalse(call["isError"])
        self.assertEqual(json.loads(call["content"][0]["text"]),expected)


if __name__ == "__main__":
    unittest.main()
