import json
import threading
import unittest
from fractions import Fraction
from http.server import ThreadingHTTPServer
from urllib.request import Request, urlopen

import numpy as np
from engine import ToolError
from panel import PanelHandler
from transfer import conductor_transfer


def cell(result, d, e):
    return next(c for c in result["cells"] if (c["source"], c["target"]) == (d, e))


class TransferTests(unittest.TestCase):
    def test_lean_tone_and_real_pair(self):
        tone = conductor_transfer(720, [[719, 1, 0]])
        self.assertEqual(cell(tone, 720, 720)["energy"], "720")
        pair = conductor_transfer(720, [[719, "1/2", 0], [1, "1/2", 0]])
        self.assertEqual(pair["input_energy"]["720"], "360")

    def test_bracket_and_truncation(self):
        r = conductor_transfer(720, [[7, 1, 0], [359, 1, 0]], "witt", generator=1)
        c = cell(r, 720, 90)
        self.assertEqual(c["output_modes"], [[8, "-6", "0"]])
        self.assertEqual(c["energy"], "25920")
        self.assertNotIn(360, [row[0] for c in r["cells"] for row in c["output_modes"]])

    def test_cancellation_and_zero_block(self):
        matrix = [[1, 2, 1, 0], [3, 2, -1, 0], [0, 0, 0, 1], [0, 0, 0, -1]]
        r = conductor_transfer(4, [[1, 1, 0], [3, 1, 0]], "sparse", matrix)
        self.assertEqual(len(r["cells"]), 1)
        c = cell(r, 4, 2)
        self.assertEqual((c["status"], c["energy"], len(c["terms"])), ("silent_for_input", "0", 2))
        self.assertEqual(r["missing_cell_status"], "zero_block")

    def test_duplicate_modes_and_gaussian_rationals(self):
        c = cell(conductor_transfer(4, [[1, 1, "1/3"], [1, -1, "2/3"]],
                                    "sparse", [[1, 2, "1/2", "1/3"]]), 4, 2)
        self.assertEqual(c["output_modes"], [[2, "-1/3", "1/2"]])
        self.assertEqual(c["energy"], "13/9")

    def test_every_block_against_dense_synthesis(self):
        for n in range(1, 13):
            modes = [[k, k-2, 1] for k in range(n)]
            entries = [[k, h, h-2, k+1] for k in range(n) for h in range(n) if (k+h)%3 != 2]
            r = conductor_transfer(n, modes, "sparse", entries)
            a = np.array([complex(x,y) for _,x,y in modes])
            matrix = np.zeros((n,n), dtype=complex)
            for k,h,x,y in entries:
                matrix[h,k] = complex(x,y)
            labels = n // np.gcd(n, np.arange(n))
            for d in r["conductors"]:
                for e in r["conductors"]:
                    block = matrix * (labels[:,None] == e) * (labels[None,:] == d)
                    c = next((c for c in r["cells"] if (c["source"],c["target"]) == (d,e)), None)
                    self.assertEqual(c is not None, bool(np.any(block)))
                    signal = n * np.fft.ifft(block @ a)
                    expected = float(np.vdot(signal, signal).real)
                    self.assertAlmostEqual(float(Fraction(c["energy"])) if c else 0, expected, places=6)

    def test_invalid_matrix(self):
        for args in [dict(N=3, modes=[[3,0,1]]), dict(N=4,modes=[[1,"1/0",0]]),
                     dict(N=4,modes=[],operator="sparse"), dict(N=4,modes=[],generator=1),
                     dict(N=4,modes=[[True,0,0]]), dict(N=4,modes=[],operator="witt",generator=2)]:
            with self.assertRaises(ToolError):
                conductor_transfer(**args)

    def test_http_matches_core(self):
        with ThreadingHTTPServer(("127.0.0.1", 0), PanelHandler) as server:
            worker = threading.Thread(target=server.handle_request)
            worker.start()
            try:
                request = Request(f"http://127.0.0.1:{server.server_port}/transfer",
                                  data=b'{"N":4,"modes":[[1,0,1]]}',
                                  headers={"Content-Type": "application/json"})
                with urlopen(request, timeout=5) as response:
                    self.assertEqual(json.load(response), conductor_transfer(4, [[1,0,1]]))
            finally:
                worker.join(timeout=5)


if __name__ == "__main__":
    unittest.main()
