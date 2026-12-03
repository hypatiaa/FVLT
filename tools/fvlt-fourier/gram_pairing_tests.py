"""Exact finite witnesses and public-interface checks for GramPairing."""

import json
from pathlib import Path
import subprocess
import sys
import unittest

from engine import ToolError
from gram_pairing import gram_pairing
from mcp_server import SERVER_VERSION, TOOLS


H = [[0, 1], [1, 0]]
E0 = [[1], [0]]
E1 = [[0], [1]]
SCALE = [[2, 0], [0, "1/2"]]
I2 = [[1, 0], [0, 1]]
ZERO = ["0", "0"]
ONE = ["1", "0"]
IMAG = ["0", "1"]


class GramPairingTests(unittest.TestCase):
    def test_invisible_hyperbolic_isometry(self):
        r = gram_pairing(H, E0, SCALE)
        self.assertTrue(r["is_isometry"])
        self.assertTrue(r["moves_marked"])
        self.assertEqual(r["residual"], [[ONE], [ZERO]])
        self.assertEqual(r["pairing_defect"], [[ZERO]])
        self.assertFalse(r["pairing_detects_movement"])
        self.assertEqual(r["first_moved_column"], 0)
        self.assertEqual(r["first_moved_residual"], [ONE, ZERO])
        self.assertEqual(r["direction_kernel_basis"], [[ONE], [ZERO]])
        self.assertEqual(r["columns"], [dict(column=0, moved=True, detected=False,
                                              in_probe_kernel=True, in_ambient_radical=False,
                                              in_directions=True)])

    def test_unipotent_complex_shear(self):
        r = gram_pairing(H, I2, [[1, 0], [[0, 1], 1]])
        self.assertTrue(r["preserves_form"])
        self.assertEqual(r["transporter_rank"], 2)
        self.assertEqual(r["residual"], [[ZERO, ZERO], [IMAG, ZERO]])
        self.assertEqual(r["pairing_defect"], [[IMAG, ZERO], [ZERO, ZERO]])
        self.assertTrue(r["separates_directions"])
        self.assertTrue(r["pairing_detects_movement"])
        self.assertEqual([c["detected"] for c in r["columns"]], [True, False])
        self.assertEqual(r["ambient_kernel_basis"], [[], []])

    def test_fixed_and_mixed_markings(self):
        r = gram_pairing(H, I2, I2)
        self.assertFalse(r["moves_marked"])
        self.assertIsNone(r["first_moved_column"])
        self.assertIsNone(r["first_moved_residual"])
        self.assertTrue(r["residual_in_pairing_kernel"])
        r = gram_pairing(I2, I2, [[1, 0], [0, 2]])
        self.assertEqual(r["first_moved_column"], 1)
        self.assertEqual(r["first_moved_residual"], [ZERO, ONE])
        self.assertFalse(r["preserves_form"])
        self.assertTrue(r["transporter_invertible"])
        self.assertEqual(r["isometry_defect"], [[ZERO, ZERO], [ZERO, ["3", "0"]]])

    def test_complex_hermitian_orientation(self):
        r = gram_pairing([[1, [0, 1]], [[0, -1], 2]], [[[0, 1]], [1]],
                          [[2, 0], [0, 2]], probes=[[1], [[0, 1]]])
        self.assertEqual(r["marked_pairing_defect"], [[["5", "0"]]])
        self.assertEqual(r["pairing_defect"], [[["0", "-1"]]])
        self.assertEqual(r["direction_probe_matrix"], [[ZERO, ["0", "-1"]]])

    def test_directions_and_nonreal_kernel_basis(self):
        r = gram_pairing(H, E0, SCALE, directions=E1)
        self.assertTrue(r["separates_directions"])
        self.assertFalse(r["residual_in_directions"])
        self.assertFalse(r["pairing_detects_movement"])
        r = gram_pairing(H, E0, SCALE, probes=E1, directions=E0)
        self.assertTrue(r["residual_in_directions"] and r["separates_directions"])
        self.assertTrue(r["pairing_detects_movement"])
        self.assertEqual(r["marked_pairing_defect"], [[ZERO]])
        r = gram_pairing(I2, E0, I2, probes=[[1], [[0, 1]]],
                         directions=[[2, 0], [0, [0, 1]]])
        self.assertEqual((r["direction_rank"], r["direction_nullity"]), (1, 1))
        self.assertEqual(r["direction_kernel_basis"], [[["-1/2", "0"]], [ONE]])
        self.assertEqual(r["ambient_kernel_basis"], [[["-1", "0"]], [IMAG]])

    def test_zero_subspaces(self):
        empty = [[], []]
        r = gram_pairing(H, E0, SCALE, probes=empty)
        self.assertEqual((r["direction_rank"], r["direction_nullity"]), (0, 2))
        self.assertEqual(r["pairing_defect"], [])
        self.assertEqual(r["ambient_kernel_basis"], [[ONE, ZERO], [ZERO, ONE]])
        r = gram_pairing(H, E0, SCALE, directions=empty)
        self.assertEqual(r["direction_probe_matrix"], [[]])
        self.assertEqual((r["direction_rank"], r["direction_nullity"]), (0, 0))
        self.assertTrue(r["separates_directions"])
        self.assertFalse(r["residual_in_directions"])
        self.assertEqual(r["ambient_kernel_basis"], empty)

    def test_singular_preserver_and_radical(self):
        r = gram_pairing([[1, 0], [0, 0]], E1, [[1, 0], [0, 0]])
        self.assertTrue(r["preserves_form"])
        self.assertFalse(r["transporter_invertible"])
        self.assertFalse(r["is_isometry"])
        self.assertTrue(r["columns"][0]["moved"] and r["columns"][0]["in_ambient_radical"])

    def test_endpoint_image(self):
        by_map = gram_pairing(H, E0, SCALE)
        by_image = gram_pairing(H, E0, image=[[2], [0]])
        diagnostics = {"isometry_defect", "preserves_form", "transporter_rank",
                       "transporter_invertible", "is_isometry"}
        self.assertEqual(by_image["input_mode"], "image")
        self.assertTrue(all(by_image[key] is None for key in diagnostics))
        for key in by_image.keys() - diagnostics - {"input_mode"}:
            self.assertEqual(by_image[key], by_map[key])
        # F=0 with Y nonzero cannot be induced by a linear map.
        self.assertTrue(gram_pairing([[1]], [[0]], image=[[1]], probes=[[1]])["pairing_detects_movement"])
        with self.assertRaisesRegex(ToolError, "same shape"):
            gram_pairing(H, E0, image=I2)

    def test_invalid_shapes_and_scalars(self):
        valid = dict(gram=H, marked=E0, transporter=SCALE)
        for change in (dict(gram=[]), dict(gram=[[0, 1], [0, 0]]), dict(gram=[[[0, 1]]]),
                       dict(gram=[[0], [0]]), dict(marked=[[]]), dict(marked=[[0], [1, 2]]),
                       dict(marked=[[1]]), dict(transporter=[[1], [0]]), dict(probes=[]),
                       dict(directions=[[1, 2], [2, 4]]), dict(probes=[[1]*9, [0]*9])):
            with self.subTest(change=change), self.assertRaises(ToolError):
                gram_pairing(**(valid | change))
        for val in (True, 0.1, "1/0", "0.5", "1e2", 10**80, [0], [0, "1.0"], None):
            with self.subTest(val=val), self.assertRaises(ToolError):
                gram_pairing([[1]], [[val]], [[1]])

    def test_budgeted_exact_output(self):
        primes = (2, 3, 5, 7, 11, 13, 17, 19)
        denominators = []
        for prime in primes:
            d = prime
            while d * prime < 10**30:
                d *= prime
            denominators.append(d)
        ident = [[int(i == j) for j in range(8)] for i in range(8)]
        scale = [[2*z for z in row] for row in ident]
        with self.assertRaisesRegex(ToolError, "256 digits"):
            gram_pairing(ident, [[f"1/{d}"] for d in denominators], scale)

    def test_public_entry_points(self):
        args = dict(gram=H, marked=E0, transporter=SCALE, probes=E1, directions=E0)
        root = Path(__file__).parent
        expected = gram_pairing(**args)
        base = {k: v for k, v in args.items() if k != "transporter"}
        by_image = base | {"image": [[2], [0]]}
        valid = [(args, expected), (by_image, gram_pairing(**by_image))]
        invalid = [base, by_image | {"transporter": SCALE}, args | {"probes": [[0.5]]}]
        def cli(arguments):
            return subprocess.run([sys.executable, "-B", str(root / "cli.py"), "gram_pairing",
                                   "--json", json.dumps(arguments)], capture_output=True, text=True)
        for arguments, wanted in valid:
            reply = cli(arguments)
            self.assertEqual(reply.returncode, 0, reply.stderr)
            self.assertEqual(json.loads(reply.stdout), wanted)
        for arguments in invalid:
            reply = cli(arguments)
            self.assertEqual(reply.returncode, 2)
            self.assertEqual(json.loads(reply.stderr)["error"], "INVALID_ARGUMENT")
        calls = [dict(method="initialize"), dict(method="tools/list")]
        for arguments in [a for a, _ in valid] + invalid:
            calls.append(dict(method="tools/call", params=dict(name="GramPairing", arguments=arguments)))
        requests = [dict(jsonrpc="2.0", id=i, **request) for i, request in enumerate(calls)]
        server = subprocess.run([sys.executable, "-B", str(root / "mcp_server.py")],
                                input="".join(json.dumps(row)+"\n" for row in requests),
                                capture_output=True, text=True, check=True)
        init, listing, *replies = [json.loads(line) for line in server.stdout.splitlines()]
        self.assertEqual(init["result"]["serverInfo"]["version"], SERVER_VERSION)
        self.assertEqual(len(listing["result"]["tools"]), len(TOOLS))
        self.assertIn("GramPairing", [t["name"] for t in listing["result"]["tools"]])
        for result, (_, wanted) in zip(replies, valid):
            self.assertFalse(result["result"]["isError"])
            self.assertEqual(json.loads(result["result"]["content"][0]["text"]), wanted)
        self.assertTrue(all(reply["result"]["isError"] for reply in replies[len(valid):]))


if __name__ == "__main__":
    unittest.main()
